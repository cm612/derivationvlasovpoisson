module

public import VPFPChaos.Limit.Translate
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Group G, part 7: the dual semigroup `P_τ` (blueprint `LIMIT.md`, G7 and section 6)

Gaussian domination of the translated kernels, the derivative in `v` of the dual semigroup
`P_τ` (`Pfree_gradv_bound`, formula `∇_v P_τ g(z) = -∫ gamD(q) g(x+τv+a, v+b) dq`), the pairings
of `S_τ` and `S_τ ∇_v·` with bounded functions (`Sfree_pairing`, `SdivV_pairing`), and the
continuity in `τ` of `P_τ g` and `∇_v P_τ g` (`Pfree_time_continuous`).

Main declarations: `gauss_shift_core`, `Pfree_gradv_bound`, `Sfree_pairing`, `SdivV_pairing`,
`Pfree_time_continuous`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal


/-- Integrability of a Gaussian on the phase space `Pos × Pos`. -/
theorem gauss_phase_integrable {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun w : Phase => Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) := by
  rw [Measure.volume_eq_prod Pos Pos]
  have h := (integrable_gauss_pos hlam).mul_prod (integrable_gauss_pos hlam)
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  show Real.exp (-lam * ‖w.1‖ ^ 2) * Real.exp (-lam * ‖w.2‖ ^ 2) = _
  rw [← Real.exp_add]
  congr 1
  ring

/-- Exponential-quadratic bound used for the Gaussian domination. -/
theorem exp_Q_bound {m C1 C2 Q N : ℝ} (hm : 0 < m) (hC1 : 0 < C1) (hQ : 0 ≤ Q)
    (hN : N ≤ C1 * Q + C2) :
    Real.exp (-(m / 2) * Q) ≤ Real.exp ((m / 2) * (C2 / C1)) * Real.exp (-(m / (2 * C1)) * N) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (m / (2 * C1)) * N ≤ (m / (2 * C1)) * (C1 * Q + C2) :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  have h2 : (m / (2 * C1)) * (C1 * Q + C2) = (m / 2) * Q + (m / 2) * (C2 / C1) := by
    field_simp
  linarith

/-- Elementary inequality `1 + x ≤ C e^{x}` used in the domination. -/
theorem one_add_le_mul_exp {m Q : ℝ} (hm : 0 < m) (hQ : 0 ≤ Q) :
    1 + Q ≤ max 1 (2 / m) * Real.exp ((m / 2) * Q) := by
  have h1 : 1 + (m / 2) * Q ≤ Real.exp ((m / 2) * Q) := by
    linarith [Real.add_one_le_exp ((m / 2) * Q)]
  have hK1 : 1 ≤ max 1 (2 / m) := le_max_left _ _
  have hK2 : 2 / m ≤ max 1 (2 / m) := le_max_right _ _
  have hK0 : 0 ≤ max 1 (2 / m) := by linarith
  have hQK : Q ≤ max 1 (2 / m) * ((m / 2) * Q) := by
    have h3 : (2 / m) * ((m / 2) * Q) ≤ max 1 (2 / m) * ((m / 2) * Q) :=
      mul_le_mul_of_nonneg_right hK2 (by positivity)
    have e : (2 / m) * ((m / 2) * Q) = Q := by field_simp
    linarith
  have h2 : 1 + Q ≤ max 1 (2 / m) * (1 + (m / 2) * Q) := by
    have e : max 1 (2 / m) * (1 + (m / 2) * Q) = max 1 (2 / m) + max 1 (2 / m) * ((m / 2) * Q) := by
      ring
    linarith
  calc 1 + Q ≤ max 1 (2 / m) * (1 + (m / 2) * Q) := h2
    _ ≤ max 1 (2 / m) * Real.exp ((m / 2) * Q) := mul_le_mul_of_nonneg_left h1 hK0

/-- Polynomial inequality for three terms, used for the quadratic comparison. -/
theorem three_term_ineq (a b t R : ℝ) :
    (a + t * b + R) ^ 2 + (b + R) ^ 2 ≤ (5 + 3 * t ^ 2) * (a ^ 2 + b ^ 2) + 5 * R ^ 2 := by
  nlinarith [sq_nonneg (a - t * b), sq_nonneg (a - R), sq_nonneg (t * b - R), sq_nonneg (b - R),
    sq_nonneg a, sq_nonneg b, sq_nonneg (t * a)]

/-- Elementary inequality `a ≤ 1 + a²`. -/
theorem le_one_add_sq' (a : ℝ) : a ≤ 1 + a ^ 2 := by
  nlinarith [sq_nonneg (a - 1)]

/-- Gaussian form of `Γ_τ` in the variables `p = a - τb/2`, `r = b`. -/
theorem gam_gauss_form (σ τ : ℝ) (q : Pos × Pos) :
    gam σ τ q = (2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(3 / (σ * τ ^ 3)) * ‖q.1 - (τ / 2) • q.2‖ ^ 2) *
      ((4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / (4 * σ * τ)) * ‖q.2‖ ^ 2)) := by
  rw [gam_eq, gamA_eq_gauss, gamB_eq_gauss]

/-- Gaussian domination of translated kernels: `Γ_τ(w - s)` and `gamD_τ(w - s)` are bounded
by `K exp(-λ‖w‖²)` uniformly for `‖s‖ ≤ R`. -/
theorem gauss_shift_core (σ τ R : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (hR : 0 ≤ R) :
    ∃ K lam : ℝ, 0 < lam ∧ 0 ≤ K ∧ ∀ s : Phase, ‖s.1‖ ≤ R → ‖s.2‖ ≤ R → ∀ w : Phase,
      gam σ τ (w - s) ≤ K * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ∧
      ‖gamD σ τ (w - s)‖ ≤ K * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = min (3 / (σ * τ ^ 3)) (1 / (4 * σ * τ)) := ⟨_, rfl⟩
  have hαpos : 0 < 3 / (σ * τ ^ 3) := by positivity
  have hβpos : 0 < 1 / (4 * σ * τ) := by positivity
  have hm : 0 < m := by rw [hm_def]; exact lt_min hαpos hβpos
  have hmα : m ≤ 3 / (σ * τ ^ 3) := by rw [hm_def]; exact min_le_left _ _
  have hmβ : m ≤ 1 / (4 * σ * τ) := by rw [hm_def]; exact min_le_right _ _
  obtain ⟨CA, hCA⟩ : ∃ c : ℝ, c = (2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ c : ℝ, c = (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  have hCApos : 0 < CA := by rw [hCA]; positivity
  have hCBpos : 0 < CB := by rw [hCB]; positivity
  obtain ⟨C1, hC1⟩ : ∃ c : ℝ, c = 5 + 3 * (τ / 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ c : ℝ, c = 5 * R ^ 2 := ⟨_, rfl⟩
  have hC1pos : 0 < C1 := by rw [hC1]; positivity
  have hC2nn : 0 ≤ C2 := by rw [hC2]; positivity
  obtain ⟨A, hA⟩ : ∃ c : ℝ, c = 3 / (σ * τ ^ 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ c : ℝ, c = 1 / (2 * σ * τ) := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; positivity
  have hBpos : 0 < B := by rw [hB]; positivity
  obtain ⟨Km, hKm⟩ : ∃ c : ℝ, c = max 1 (2 / m) := ⟨_, rfl⟩
  have hK1 : 1 ≤ Km := by rw [hKm]; exact le_max_left _ _
  obtain ⟨lam, hlam⟩ : ∃ c : ℝ, c = m / (2 * C1) := ⟨_, rfl⟩
  have hlampos : 0 < lam := by rw [hlam]; positivity
  obtain ⟨E, hE⟩ : ∃ c : ℝ, c = Real.exp ((m / 2) * (C2 / C1)) := ⟨_, rfl⟩
  have hEpos : 0 < E := by rw [hE]; positivity
  have hKm0 : 0 ≤ Km := by linarith
  refine ⟨CA * CB * (1 + (A + B) * Km) * E, lam, hlampos, by positivity, ?_⟩
  intro s hs1 hs2 w
  obtain ⟨p, hp⟩ : ∃ p : Pos, p = (w - s).1 - (τ / 2) • (w - s).2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Pos, r = (w - s).2 := ⟨_, rfl⟩
  have hgamEq : gam σ τ (w - s) = CA * Real.exp (-(3 / (σ * τ ^ 3)) * ‖p‖ ^ 2) *
      (CB * Real.exp (-(1 / (4 * σ * τ)) * ‖r‖ ^ 2)) := by
    rw [gam_gauss_form, hp, hr, hCA, hCB]
  have hw1 : w.1 = p + (τ / 2) • r + s.1 := by
    rw [hp, hr]
    simp only [Prod.fst_sub, Prod.snd_sub]
    module
  have hw2 : w.2 = r + s.2 := by
    rw [hr]
    simp only [Prod.snd_sub]
    abel
  have hQ0 : 0 ≤ ‖p‖ ^ 2 + ‖r‖ ^ 2 := by positivity
  have hN : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ C1 * (‖p‖ ^ 2 + ‖r‖ ^ 2) + C2 := by
    have e1 : ‖w.1‖ ≤ ‖p‖ + (τ / 2) * ‖r‖ + R := by
      rw [hw1]
      calc ‖p + (τ / 2) • r + s.1‖ ≤ ‖p + (τ / 2) • r‖ + ‖s.1‖ := norm_add_le _ _
        _ ≤ ‖p‖ + ‖(τ / 2) • r‖ + R := add_le_add (norm_add_le _ _) hs1
        _ = ‖p‖ + (τ / 2) * ‖r‖ + R := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have e2 : ‖w.2‖ ≤ ‖r‖ + R := by
      rw [hw2]
      linarith [norm_add_le r s.2]
    have h1 : ‖w.1‖ ^ 2 ≤ (‖p‖ + (τ / 2) * ‖r‖ + R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) e1 2
    have h2 : ‖w.2‖ ^ 2 ≤ (‖r‖ + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
    have h3 := three_term_ineq ‖p‖ ‖r‖ (τ / 2) R
    rw [hC1, hC2]
    linarith
  -- Gaussian bound for `Γ_τ(w - s)` in terms of `Q = ‖p‖² + ‖r‖²`
  have hgamM : gam σ τ (w - s) ≤ CA * CB * Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := by
    rw [hgamEq]
    have hE1 : Real.exp (-(3 / (σ * τ ^ 3)) * ‖p‖ ^ 2) ≤ Real.exp (-m * ‖p‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hmα (sq_nonneg ‖p‖)
      linarith
    have hE2 : Real.exp (-(1 / (4 * σ * τ)) * ‖r‖ ^ 2) ≤ Real.exp (-m * ‖r‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hmβ (sq_nonneg ‖r‖)
      linarith
    have hprod : Real.exp (-m * ‖p‖ ^ 2) * Real.exp (-m * ‖r‖ ^ 2)
        = Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc CA * Real.exp (-(3 / (σ * τ ^ 3)) * ‖p‖ ^ 2) * (CB * Real.exp (-(1 / (4 * σ * τ)) * ‖r‖ ^ 2))
        ≤ CA * Real.exp (-m * ‖p‖ ^ 2) * (CB * Real.exp (-m * ‖r‖ ^ 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hE1 hCApos.le)
            (mul_le_mul_of_nonneg_left hE2 hCBpos.le) (by positivity) (by positivity)
      _ = CA * CB * Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := by rw [← hprod]; ring
  have hmono : Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2)) ≤ Real.exp (-(m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right (by linarith : m / 2 ≤ m) hQ0
    linarith
  have hexp := exp_Q_bound (C1 := C1) (C2 := C2) (Q := ‖p‖ ^ 2 + ‖r‖ ^ 2)
    (N := ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) hm hC1pos hQ0 hN
  rw [← hlam, ← hE] at hexp

  have hX : 0 ≤ Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := (Real.exp_pos _).le
  constructor
  · -- bound on the kernel
    calc gam σ τ (w - s) ≤ CA * CB * Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := hgamM
      _ ≤ CA * CB * Real.exp (-(m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ CA * CB * (E * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ CA * CB * (1 + (A + B) * Km) * E * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by
          have h1 : 1 ≤ 1 + (A + B) * Km := by nlinarith
          have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ CA * CB * E * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)))
          nlinarith
  · -- bound on the gradient kernel
    have hD := gamD_norm_le σ τ hσ hτ (w - s)
    rw [← hp, ← hr, ← hA, ← hB] at hD
    have hp1 : ‖p‖ ≤ 1 + (‖p‖ ^ 2 + ‖r‖ ^ 2) := by
      linarith [le_one_add_sq' ‖p‖, sq_nonneg ‖r‖]
    have hr1 : ‖r‖ ≤ 1 + (‖p‖ ^ 2 + ‖r‖ ^ 2) := by
      linarith [le_one_add_sq' ‖r‖, sq_nonneg ‖p‖]
    have hlin : A * ‖p‖ + B * ‖r‖ ≤ (A + B) * (1 + (‖p‖ ^ 2 + ‖r‖ ^ 2)) := by
      nlinarith
    have hgam0 : 0 ≤ gam σ τ (w - s) := gam_nonneg σ τ hσ hτ (w - s)
    have hD2 : ‖gamD σ τ (w - s)‖ ≤ gam σ τ (w - s) * ((A + B) * (1 + (‖p‖ ^ 2 + ‖r‖ ^ 2))) :=
      hD.trans (mul_le_mul_of_nonneg_left hlin hgam0)
    have hmul : (1 + (‖p‖ ^ 2 + ‖r‖ ^ 2)) * Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2))
        ≤ Km * Real.exp (-(m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := by
      have h1 := one_add_le_mul_exp (m := m) (Q := ‖p‖ ^ 2 + ‖r‖ ^ 2) hm hQ0
      rw [← hKm] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2))).le
      have e : Real.exp ((m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) * Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2))
          = Real.exp (-(m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 + (‖p‖ ^ 2 + ‖r‖ ^ 2)) * Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2))
          ≤ Km * Real.exp ((m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) * Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := h2
        _ = Km * (Real.exp ((m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) * Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2))) := by ring
        _ = Km * Real.exp (-(m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := by rw [e]
    have hD3 : ‖gamD σ τ (w - s)‖ ≤ CA * CB * ((A + B) * Km) * Real.exp (-(m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := by
      calc ‖gamD σ τ (w - s)‖ ≤ gam σ τ (w - s) * ((A + B) * (1 + (‖p‖ ^ 2 + ‖r‖ ^ 2))) := hD2
        _ ≤ (CA * CB * Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2))) * ((A + B) * (1 + (‖p‖ ^ 2 + ‖r‖ ^ 2))) :=
            mul_le_mul_of_nonneg_right hgamM (by positivity)
        _ = CA * CB * (A + B) * ((1 + (‖p‖ ^ 2 + ‖r‖ ^ 2)) * Real.exp (-m * (‖p‖ ^ 2 + ‖r‖ ^ 2))) := by ring
        _ ≤ CA * CB * (A + B) * (Km * Real.exp (-(m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = CA * CB * ((A + B) * Km) * Real.exp (-(m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := by ring
    calc ‖gamD σ τ (w - s)‖ ≤ CA * CB * ((A + B) * Km) * Real.exp (-(m / 2) * (‖p‖ ^ 2 + ‖r‖ ^ 2)) := hD3
      _ ≤ CA * CB * ((A + B) * Km) * (E * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ CA * CB * (1 + (A + B) * Km) * E * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by
          have h1 : CA * CB * ((A + B) * Km) ≤ CA * CB * (1 + (A + B) * Km) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ E * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)))
          linarith [h2]


/-- The shifted point `(x + τ u, u)` of the kernel `Γ_τ(w - (x + τ u, u))` in `P_τ`. -/
def shiftC (τ : ℝ) (x u : Pos) : Phase := (x + τ • u, u)

/-- Fréchet derivative of `u ↦ C exp(-c‖u‖²)`. -/
theorem hasFDerivAt_gauss_mul (C c : ℝ) (y : Pos) :
    HasFDerivAt (fun x : Pos => C * Real.exp (-c * ‖x‖ ^ 2))
      (innerSL ℝ ((-(2 * c) * (C * Real.exp (-c * ‖y‖ ^ 2))) • y)) y := by
  have h0 : HasFDerivAt (fun x : Pos => x) (ContinuousLinearMap.id ℝ Pos) y := hasFDerivAt_id y
  have h1 := ((((h0.norm_sq).const_mul (-c)).exp).const_mul C)
  convert h1 using 1
  ext h
  simp [innerSL_apply_apply, real_inner_smul_left]
  rw [real_inner_comm]
  ring

/-- Fréchet derivative of the first Gaussian factor `gamA` in its shift variable. -/
theorem hasFDerivAt_gamA (σ τ : ℝ) (y : Pos) :
    HasFDerivAt (gamA σ τ)
      (innerSL ℝ ((-(2 * (3 / (σ * τ ^ 3))) * gamA σ τ y) • y)) y := by
  have hf : gamA σ τ = fun x : Pos => (2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(3 / (σ * τ ^ 3)) * ‖x‖ ^ 2) := funext (gamA_eq_gauss σ τ)
  rw [gamA_eq_gauss σ τ y, hf]
  exact hasFDerivAt_gauss_mul _ _ y

/-- Fréchet derivative of the second Gaussian factor `gamB`. -/
theorem hasFDerivAt_gamB (σ τ : ℝ) (y : Pos) :
    HasFDerivAt (gamB σ τ)
      (innerSL ℝ ((-(2 * (1 / (4 * σ * τ))) * gamB σ τ y) • y)) y := by
  have hf : gamB σ τ = fun x : Pos => (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(1 / (4 * σ * τ)) * ‖x‖ ^ 2) := funext (gamB_eq_gauss σ τ)
  rw [gamB_eq_gauss σ τ y, hf]
  exact hasFDerivAt_gauss_mul _ _ y

/-- The `v`-derivative of the translated kernel `u ↦ Γ_τ(w - (x + τu, u))` is `⟨-gamD, ·⟩`. -/
theorem hasFDerivAt_gam_shiftC (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (x : Pos) (w : Phase) (v : Pos) :
    HasFDerivAt (fun u : Pos => gam σ τ (w - shiftC τ x u))
      (innerSL ℝ (-(gamD σ τ (w - shiftC τ x v)))) v := by
  obtain ⟨c0, hc0⟩ : ∃ c : Pos, c = w.1 - x - (τ / 2) • w.2 := ⟨_, rfl⟩
  have hfun : (fun u : Pos => gam σ τ (w - shiftC τ x u)) = fun u : Pos =>
      gamA σ τ (c0 + (-(τ / 2)) • u) * gamB σ τ (w.2 - u) := by
    funext u
    have e1 : (w - shiftC τ x u).1 - (τ / 2) • (w - shiftC τ x u).2 = c0 + (-(τ / 2)) • u := by
      simp only [shiftC, Prod.fst_sub, Prod.snd_sub, hc0]
      module
    have e2 : (w - shiftC τ x u).2 = w.2 - u := rfl
    rw [gam_eq, e1, e2]
  have hq1 : (w - shiftC τ x v).1 - (τ / 2) • (w - shiftC τ x v).2 = c0 + (-(τ / 2)) • v := by
    simp only [shiftC, Prod.fst_sub, Prod.snd_sub, hc0]
    module
  have hq2 : (w - shiftC τ x v).2 = w.2 - v := rfl
  have hL1 : HasFDerivAt (fun u : Pos => c0 + (-(τ / 2)) • u)
      ((-(τ / 2)) • ContinuousLinearMap.id ℝ Pos) v :=
    (((hasFDerivAt_id v).const_smul (-(τ / 2))).const_add c0)
  have hL2 : HasFDerivAt (fun u : Pos => w.2 - u) (-ContinuousLinearMap.id ℝ Pos) v :=
    (hasFDerivAt_id v).const_sub w.2
  have hA := (hasFDerivAt_gamA σ τ (c0 + (-(τ / 2)) • v)).comp v hL1
  have hB := (hasFDerivAt_gamB σ τ (w.2 - v)).comp v hL2
  have hprod := hA.mul hB
  rw [hfun]
  refine hprod.congr_fderiv ?_
  unfold gamD
  rw [gam_eq, hq1, hq2]
  ext h
  simp
  have hσ' : σ ≠ 0 := hσ.ne'
  have hτ' : τ ≠ 0 := hτ.ne'
  field_simp
  ring

/-- The Gaussian-form identity `P_τ g(x,v) = ∫ g(w) Γ_τ(w - (x+τv, v)) dw`. -/
theorem Pfree_eq_w (σ τ : ℝ) (hτ : 0 < τ) (g : Phase → ℝ) (x v : Pos) :
    Pfree σ τ g (x, v) = ∫ w : Phase, g w * gam σ τ (w - shiftC τ x v) := by
  unfold Pfree
  rw [if_pos hτ]
  dsimp only
  rw [← integral_add_right_eq_self (fun w : Phase => g w * gam σ τ (w - shiftC τ x v)) (shiftC τ x v)]
  congr 1
  funext q
  have hpt : (x + τ • v + q.1, v + q.2) = q + shiftC τ x v := by
    apply Prod.ext
    · simp only [shiftC, Prod.fst_add]; abel
    · simp only [shiftC, Prod.snd_add]; abel
  rw [hpt, add_sub_cancel_right, mul_comm]

/-- **Gradient of the dual semigroup.** `∇_v P_τ g(x,v) = -∫ gamD(q) g(x+τv+a, v+b) dq` for
bounded measurable `g` and `τ > 0`. -/
theorem Pfree_hasGradientAt (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) {g : Phase → ℝ} (hg : Measurable g)
    {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0) (x v0 : Pos) :
    HasGradientAt (fun v => Pfree σ τ g (x, v))
      (-∫ q : Pos × Pos, g (x + τ • v0 + q.1, v0 + q.2) • gamD σ τ q) v0 := by
  have hC0nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
  obtain ⟨R0, hR0⟩ : ∃ R : ℝ, R = ‖x‖ + τ * (‖v0‖ + 1) + (‖v0‖ + 1) := ⟨_, rfl⟩
  have hv0 : 0 ≤ ‖v0‖ + 1 := by positivity
  have hR0nn : 0 ≤ R0 := by
    rw [hR0]
    have := mul_nonneg hτ.le hv0
    positivity
  obtain ⟨K, lam, hlam, hK0, hdom⟩ := gauss_shift_core σ τ R0 hσ hτ hR0nn
  have hu : ∀ u ∈ Metric.ball v0 1, ‖u‖ ≤ ‖v0‖ + 1 := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have h1 : ‖u‖ ≤ ‖u - v0‖ + ‖v0‖ := by
      have := norm_add_le (u - v0) v0
      rw [sub_add_cancel] at this
      exact this
    linarith
  have hbd : ∀ u ∈ Metric.ball v0 1, ‖(shiftC τ x u).1‖ ≤ R0 ∧ ‖(shiftC τ x u).2‖ ≤ R0 := by
    intro u hu'
    have hu1 := hu u hu'
    have hnu : 0 ≤ ‖u‖ := norm_nonneg u
    have hτu : τ * ‖u‖ ≤ τ * (‖v0‖ + 1) := mul_le_mul_of_nonneg_left hu1 hτ.le
    have hτv : 0 ≤ τ * (‖v0‖ + 1) := mul_nonneg hτ.le hv0
    constructor
    · show ‖x + τ • u‖ ≤ R0
      have h1 : ‖x + τ • u‖ ≤ ‖x‖ + τ * ‖u‖ := by
        calc ‖x + τ • u‖ ≤ ‖x‖ + ‖τ • u‖ := norm_add_le _ _
          _ = ‖x‖ + τ * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hτ.le]
      rw [hR0]
      linarith [norm_nonneg x]
    · show ‖u‖ ≤ R0
      rw [hR0]
      linarith [norm_nonneg x]
  have hbnd_int : Integrable (fun w : Phase => C0 * K * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) :=
    (gauss_phase_integrable hlam).const_mul (C0 * K)
  have hgam_meas : ∀ u : Pos, Measurable (fun w : Phase => gam σ τ (w - shiftC τ x u)) :=
    fun u => (gam_measurable σ τ).comp (by fun_prop)
  have hgamD_meas : ∀ u : Pos, Measurable (fun w : Phase => gamD σ τ (w - shiftC τ x u)) :=
    fun u => (gamD_measurable σ τ).comp (by fun_prop)
  have hF_bd : ∀ u ∈ Metric.ball v0 1, ∀ w : Phase,
      ‖g w * gam σ τ (w - shiftC τ x u)‖ ≤ C0 * K * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by
    intro u hu' w
    obtain ⟨h1, h2⟩ := hbd u hu'
    have hg' := (hdom (shiftC τ x u) h1 h2 w).1
    rw [norm_mul, Real.norm_of_nonneg (gam_nonneg σ τ hσ hτ _)]
    calc ‖g w‖ * gam σ τ (w - shiftC τ x u)
        ≤ C0 * (K * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) :=
          mul_le_mul (by rw [Real.norm_eq_abs]; exact hC0 w) hg' (gam_nonneg σ τ hσ hτ _) hC0nn
      _ = C0 * K * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by ring
  have hφ_bd : ∀ u ∈ Metric.ball v0 1, ∀ w : Phase,
      ‖g w • -gamD σ τ (w - shiftC τ x u)‖ ≤ C0 * K * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by
    intro u hu' w
    obtain ⟨h1, h2⟩ := hbd u hu'
    have hD' := (hdom (shiftC τ x u) h1 h2 w).2
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    calc |g w| * ‖gamD σ τ (w - shiftC τ x u)‖
        ≤ C0 * (K * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) :=
          mul_le_mul (hC0 w) hD' (norm_nonneg _) hC0nn
      _ = C0 * K * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by ring
  have hdiff : ∀ (w : Phase) (u : Pos),
      HasFDerivAt (fun u : Pos => g w * gam σ τ (w - shiftC τ x u))
        (innerSL ℝ (g w • -gamD σ τ (w - shiftC τ x u))) u := by
    intro w u
    refine ((hasFDerivAt_gam_shiftC σ τ hσ hτ x w u).const_mul (g w)).congr_fderiv ?_
    ext h
    simp [innerSL_apply_apply, real_inner_smul_left]
  have hmeasφ : ∀ u : Pos, Measurable (fun w : Phase => g w • -gamD σ τ (w - shiftC τ x u)) :=
    fun u => hg.smul (hgamD_meas u).neg
  have hintφ : Integrable (fun w : Phase => g w • -gamD σ τ (w - shiftC τ x v0)) :=
    Integrable.mono' hbnd_int (hmeasφ v0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hφ_bd v0 (Metric.mem_ball_self one_pos) w)
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u w => g w * gam σ τ (w - shiftC τ x u))
    (F' := fun u w => innerSL ℝ (g w • -gamD σ τ (w - shiftC τ x u)))
    (μ := volume) (x₀ := v0) (s := Metric.ball v0 1)
    (bound := fun w : Phase => C0 * K * Real.exp (-lam * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)))
    (Metric.ball_mem_nhds v0 one_pos)
    (Filter.Eventually.of_forall fun u => (hg.mul (hgam_meas u)).aestronglyMeasurable)
    (Integrable.mono' hbnd_int ((hg.mul (hgam_meas v0)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => hF_bd v0 (Metric.mem_ball_self one_pos) w))
    ((innerSL ℝ).continuous.measurable.comp (hmeasφ v0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w u hu => by
      show ‖innerSL ℝ (g w • -gamD σ τ (w - shiftC τ x u))‖ ≤ _
      rw [innerSL_apply_norm]
      exact hφ_bd u hu w)
    hbnd_int
    (Filter.Eventually.of_forall fun w u _ => hdiff w u)
  have hintegral : (∫ w : Phase, innerSL ℝ (g w • -gamD σ τ (w - shiftC τ x v0)) ∂volume)
      = innerSL ℝ (∫ w : Phase, g w • -gamD σ τ (w - shiftC τ x v0) ∂volume) :=
    ContinuousLinearMap.integral_comp_comm (innerSL ℝ) hintφ
  have hpt : ∀ q : Pos × Pos, q + shiftC τ x v0 = (x + τ • v0 + q.1, v0 + q.2) := by
    intro q
    apply Prod.ext
    · simp only [shiftC, Prod.fst_add]; abel
    · simp only [shiftC, Prod.snd_add]; abel
  have hV : (∫ w : Phase, g w • -gamD σ τ (w - shiftC τ x v0) ∂volume)
      = -∫ q : Pos × Pos, g (x + τ • v0 + q.1, v0 + q.2) • gamD σ τ q := by
    rw [← integral_add_right_eq_self (fun w : Phase => g w • -gamD σ τ (w - shiftC τ x v0))
      (shiftC τ x v0), ← integral_neg]
    congr 1
    funext q
    simp only [add_sub_cancel_right]
    rw [hpt, smul_neg]
  have hfunEq : (fun u : Pos => ∫ w : Phase, g w * gam σ τ (w - shiftC τ x u) ∂volume)
      = fun v : Pos => Pfree σ τ g (x, v) :=
    funext fun u => (Pfree_eq_w σ τ hτ g x u).symm
  have hdual : ∀ V : Pos, InnerProductSpace.toDual ℝ Pos V = innerSL ℝ V := fun V => by
    ext h
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have key : HasFDerivAt (fun v : Pos => Pfree σ τ g (x, v))
      (innerSL ℝ (∫ w : Phase, g w • -gamD σ τ (w - shiftC τ x v0) ∂volume)) v0 := by
    rw [← hfunEq, ← hintegral]
    exact hder
  rw [hasGradientAt_iff_hasFDerivAt, ← hV, hdual]
  exact key

/-- The `L¹` norm of `gamD` is `O(τ^{-1/2})` uniformly in `τ ∈ (0, 1]`. -/
theorem gamD_l1_bound (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) {C10 C01 : ℝ}
    (hI10 : Integrable (momI σ τ 1 0) (volume : Measure (Pos × Pos)))
    (hI01 : Integrable (momI σ τ 0 1) (volume : Measure (Pos × Pos)))
    (hM10 : ∫ q : Pos × Pos, momI σ τ 1 0 q ≤ C10) (hM01 : ∫ q : Pos × Pos, momI σ τ 0 1 q ≤ C01) :
    ∫ q : Pos × Pos, ‖gamD σ τ q‖
      ≤ (3 / σ * C10 + 1 / (2 * σ) * C01) * τ ^ (-(1 / 2 : ℝ)) := by
  have hτp : 0 < τ := hτ.1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = τ ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos hτp _
  have hτs : τ = s ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hτp.le]
    norm_num
  have h32 : τ ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hτp.le]
    norm_num
  have hm12 : τ ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
    rw [hs, Real.rpow_neg hτp.le]
  have hpt : ∀ q : Pos × Pos, ‖gamD σ τ q‖ ≤
      (3 / (σ * τ ^ 2)) * τ ^ (3 / 2 : ℝ) * momI σ τ 1 0 q
        + (1 / (2 * σ * τ)) * τ ^ (1 / 2 : ℝ) * momI σ τ 0 1 q := by
    intro q
    have hD := gamD_norm_le σ τ hσ hτp q
    have hgam0 : 0 ≤ gam σ τ q := gam_nonneg σ τ hσ hτp q
    have hjb : 1 ≤ jb q.2 ^ 4 := one_le_pow₀ (jb_one_le q.2)
    have hX1 : 0 < τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hτp _
    have hX2 : 0 < τ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτp _
    have k1 : gam σ τ q * ‖q.1 - (τ / 2) • q.2‖ ≤ τ ^ (3 / 2 : ℝ) * momI σ τ 1 0 q := by
      unfold momI
      rw [pow_one, pow_zero, mul_one]
      have e : τ ^ (3 / 2 : ℝ) * (‖q.1 - (τ / 2) • q.2‖ / τ ^ (3 / 2 : ℝ) * jb q.2 ^ 4 * gam σ τ q)
          = ‖q.1 - (τ / 2) • q.2‖ * (jb q.2 ^ 4 * gam σ τ q) := by
        field_simp
      rw [e]
      have hn : 0 ≤ ‖q.1 - (τ / 2) • q.2‖ := norm_nonneg _
      have h1 : gam σ τ q * ‖q.1 - (τ / 2) • q.2‖ ≤ ‖q.1 - (τ / 2) • q.2‖ * (gam σ τ q * jb q.2 ^ 4) := by
        have := mul_le_mul_of_nonneg_left hjb (mul_nonneg hn hgam0)
        nlinarith
      linarith [mul_comm (gam σ τ q) (jb q.2 ^ 4)]
    have k2 : gam σ τ q * ‖q.2‖ ≤ τ ^ (1 / 2 : ℝ) * momI σ τ 0 1 q := by
      unfold momI
      rw [pow_one, pow_zero, one_mul]
      have e : τ ^ (1 / 2 : ℝ) * (‖q.2‖ / τ ^ (1 / 2 : ℝ) * jb q.2 ^ 4 * gam σ τ q)
          = ‖q.2‖ * (jb q.2 ^ 4 * gam σ τ q) := by
        field_simp
      rw [e]
      have hn : 0 ≤ ‖q.2‖ := norm_nonneg _
      have h1 : gam σ τ q * ‖q.2‖ ≤ ‖q.2‖ * (gam σ τ q * jb q.2 ^ 4) := by
        have := mul_le_mul_of_nonneg_left hjb (mul_nonneg hn hgam0)
        nlinarith
      linarith [mul_comm (gam σ τ q) (jb q.2 ^ 4)]
    have hA0 : 0 ≤ 3 / (σ * τ ^ 2) := by positivity
    have hB0 : 0 ≤ 1 / (2 * σ * τ) := by positivity
    calc ‖gamD σ τ q‖ ≤ gam σ τ q * ((3 / (σ * τ ^ 2)) * ‖q.1 - (τ / 2) • q.2‖
          + (1 / (2 * σ * τ)) * ‖q.2‖) := hD
      _ = (3 / (σ * τ ^ 2)) * (gam σ τ q * ‖q.1 - (τ / 2) • q.2‖)
          + (1 / (2 * σ * τ)) * (gam σ τ q * ‖q.2‖) := by ring
      _ ≤ (3 / (σ * τ ^ 2)) * (τ ^ (3 / 2 : ℝ) * momI σ τ 1 0 q)
          + (1 / (2 * σ * τ)) * (τ ^ (1 / 2 : ℝ) * momI σ τ 0 1 q) :=
          add_le_add (mul_le_mul_of_nonneg_left k1 hA0) (mul_le_mul_of_nonneg_left k2 hB0)
      _ = _ := by ring
  have hA0 : 0 ≤ 3 / (σ * τ ^ 2) * τ ^ (3 / 2 : ℝ) := by positivity
  have hB0 : 0 ≤ 1 / (2 * σ * τ) * τ ^ (1 / 2 : ℝ) := by positivity
  have hint : Integrable (fun q : Pos × Pos =>
      (3 / (σ * τ ^ 2)) * τ ^ (3 / 2 : ℝ) * momI σ τ 1 0 q
        + (1 / (2 * σ * τ)) * τ ^ (1 / 2 : ℝ) * momI σ τ 0 1 q) :=
    (hI10.const_mul _).add (hI01.const_mul _)
  calc ∫ q : Pos × Pos, ‖gamD σ τ q‖
      ≤ ∫ q : Pos × Pos, ((3 / (σ * τ ^ 2)) * τ ^ (3 / 2 : ℝ) * momI σ τ 1 0 q
        + (1 / (2 * σ * τ)) * τ ^ (1 / 2 : ℝ) * momI σ τ 0 1 q) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => norm_nonneg _) hint
          (Filter.Eventually.of_forall hpt)
    _ = (3 / (σ * τ ^ 2)) * τ ^ (3 / 2 : ℝ) * (∫ q : Pos × Pos, momI σ τ 1 0 q)
        + (1 / (2 * σ * τ)) * τ ^ (1 / 2 : ℝ) * (∫ q : Pos × Pos, momI σ τ 0 1 q) := by
        rw [integral_add (hI10.const_mul _) (hI01.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ (3 / (σ * τ ^ 2)) * τ ^ (3 / 2 : ℝ) * C10
        + (1 / (2 * σ * τ)) * τ ^ (1 / 2 : ℝ) * C01 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hM10 hA0
        · exact mul_le_mul_of_nonneg_left hM01 hB0
    _ = (3 / σ * C10 + 1 / (2 * σ) * C01) * τ ^ (-(1 / 2 : ℝ)) := by
        rw [h32, hm12, ← hs, hτs]
        field_simp

/-- **Gradient bound for the dual semigroup (G7, first part).** -/
theorem Pfree_gradv_bound (σ : ℝ) (hσ : 0 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
    ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z : Phase, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g z.2 ∧
        ‖g‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0 := by
  obtain ⟨C10, hC10, hC10'⟩ := gam_moments σ hσ 1 0
  obtain ⟨C01, hC01, hC01'⟩ := gam_moments σ hσ 0 1
  refine ⟨3 / σ * C10 + 1 / (2 * σ) * C01, by positivity, ?_⟩
  intro τ hτ φ C0 hφ hφC0 z
  have hτp : 0 < τ := hτ.1
  have hC0nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hφC0 0)
  have hl1 := gamD_l1_bound σ hσ hτ
    (show Integrable (momI σ τ 1 0) (volume : Measure (Pos × Pos)) from (hC10' τ hτ).1)
    (show Integrable (momI σ τ 0 1) (volume : Measure (Pos × Pos)) from (hC01' τ hτ).1)
    (show ∫ q : Pos × Pos, momI σ τ 1 0 q ≤ C10 from (hC10' τ hτ).2)
    (show ∫ q : Pos × Pos, momI σ τ 0 1 q ≤ C01 from (hC01' τ hτ).2)
  have hint_norm : Integrable (fun q : Pos × Pos => ‖gamD σ τ q‖) := by
    refine Integrable.mono' (integrable_gamD_jb σ hσ hτ) (gamD_measurable σ τ).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (jb_one_le q.2))
  refine ⟨-∫ q : Pos × Pos, φ (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD σ τ q,
    Pfree_hasGradientAt σ τ hσ hτp hφ hφC0 z.1 z.2, ?_⟩
  calc ‖-∫ q : Pos × Pos, φ (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD σ τ q‖
      = ‖∫ q : Pos × Pos, φ (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD σ τ q‖ := norm_neg _
    _ ≤ ∫ q : Pos × Pos, C0 * ‖gamD σ τ q‖ := by
        refine norm_integral_le_of_norm_le (hint_norm.const_mul C0) (Filter.Eventually.of_forall fun q => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hφC0 _) (norm_nonneg _)
    _ = C0 * ∫ q : Pos × Pos, ‖gamD σ τ q‖ := integral_const_mul _ _
    _ ≤ C0 * ((3 / σ * C10 + 1 / (2 * σ) * C01) * τ ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hl1 hC0nn
    _ = (3 / σ * C10 + 1 / (2 * σ) * C01) * τ ^ (-(1 / 2 : ℝ)) * C0 := by ring

/-! ## Pairings: the shear invariance and Fubini on `Ω × ℝ⁶` -/

/-- Bochner version of the shear invariance on the domain. -/
theorem integral_shear_domain (G : Geometry) (τ : ℝ) (q : Pos × Pos) {F : Phase → ℝ}
    (hF : Measurable F) (hper : ∀ y ∈ G.periods, ∀ z : Phase, F (z.1 + y, z.2) = F z)
    (hFi : Integrable F (volume.restrict G.domain)) :
    ∫ z in G.domain, F (shearPt τ q z) = ∫ z in G.domain, F z := by
  have hshear : Measurable (fun z : Phase => shearPt τ q z) := by
    unfold shearPt; fun_prop
  have key : ∀ f : Phase → ℝ, Measurable f → (∀ y ∈ G.periods, ∀ z : Phase, f (z.1 + y, z.2) = f z) →
      ∫⁻ z in G.domain, ENNReal.ofReal (f (shearPt τ q z)) = ∫⁻ z in G.domain, ENNReal.ofReal (f z) :=
    fun f hf hfp => lintegral_shear_domain G τ q (F := fun z => ENNReal.ofReal (f z))
      (ENNReal.measurable_ofReal.comp hf) (fun y hy z => by simp only [hfp y hy z])
  have hint' : Integrable (fun z => F (shearPt τ q z)) (volume.restrict G.domain) := by
    refine ⟨(hF.comp hshear).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have h := lintegral_shear_domain G τ q (F := fun z => ‖F z‖ₑ) hF.enorm
      (fun y hy z => by simp only [hper y hy z])
    rw [h]
    exact hFi.2
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint',
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFi]
  have k1 := key F hF hper
  have k2 := key (fun z => -F z) hF.neg (fun y hy z => by simp only [hper y hy z])
  rw [k1, k2]

/-- Integrability on `(volume.restrict Ω).prod volume` of a function with a bound
`‖Φ z q‖ ≤ κ q · B z q`, where `∫_Ω B(·, q)` is bounded uniformly in `q`. -/
theorem integrable_fubini_domain (G : Geometry) {κ : Pos × Pos → ℝ} (hκ0 : ∀ q, 0 ≤ κ q)
    (hκi : Integrable κ) (hκm : Measurable κ) {Φ B : Phase → Pos × Pos → ℝ}
    (hΦm : Measurable (fun p : Phase × (Pos × Pos) => Φ p.1 p.2))
    (hBm : Measurable (fun p : Phase × (Pos × Pos) => B p.1 p.2)) (hB0 : ∀ z q, 0 ≤ B z q)
    (hΦb : ∀ z q, ‖Φ z q‖ ≤ κ q * B z q) {M : ℝ≥0∞} (hM : M < ⊤)
    (hBint : ∀ q, ∫⁻ z in G.domain, ENNReal.ofReal (B z q) ≤ M) :
    Integrable (fun p : Phase × (Pos × Pos) => Φ p.1 p.2)
      ((volume.restrict G.domain).prod volume) := by
  refine ⟨hΦm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hnorm : Measurable (fun p : Phase × (Pos × Pos) => ‖Φ p.1 p.2‖ₑ) := hΦm.enorm
  rw [lintegral_prod _ hnorm.aemeasurable]
  have hbound : ∀ z : Phase, ∫⁻ q, ‖Φ z q‖ₑ ≤ ∫⁻ q, ENNReal.ofReal (κ q) * ENNReal.ofReal (B z q) := by
    intro z
    refine lintegral_mono fun q => ?_
    rw [← ENNReal.ofReal_mul (hκ0 q), ← ofReal_norm_real]
    exact ENNReal.ofReal_le_ofReal (hΦb z q)
  have hswap : ∫⁻ z in G.domain, ∫⁻ q, ENNReal.ofReal (κ q) * ENNReal.ofReal (B z q)
      = ∫⁻ q, ∫⁻ z in G.domain, ENNReal.ofReal (κ q) * ENNReal.ofReal (B z q) := by
    apply lintegral_lintegral_swap
    exact ((ENNReal.measurable_ofReal.comp (hκm.comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp hBm)).aemeasurable
  calc ∫⁻ z in G.domain, ∫⁻ q, ‖Φ z q‖ₑ
      ≤ ∫⁻ z in G.domain, ∫⁻ q, ENNReal.ofReal (κ q) * ENNReal.ofReal (B z q) :=
        lintegral_mono fun z => hbound z
    _ = ∫⁻ q, ∫⁻ z in G.domain, ENNReal.ofReal (κ q) * ENNReal.ofReal (B z q) := hswap
    _ ≤ ∫⁻ q, ENNReal.ofReal (κ q) * M := by
        refine lintegral_mono fun q => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact hBint q
    _ < ⊤ := by
        rw [lintegral_mul_const' _ _ hM.ne]
        exact ENNReal.mul_lt_top hκi.lintegral_lt_top hM

/-- Real-valued version of `ENNReal.ofReal ‖x‖ = ‖x‖ₑ`. -/
theorem ofReal_norm_eq_enorm_real (x : ℝ) : ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs]

/-- `ENNReal.ofReal ‖x‖ = ‖x‖ₑ` for a normed group. -/
theorem ofReal_norm_eq_enorm_gen {E : Type*} [NormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := ofReal_norm x

/-- Inverse of `shearPt`: `w ↦ (w.1 + τ w.2 + a, w.2 + b)` for `q = (a, b)`. -/
def shearInv (τ : ℝ) (q : Pos × Pos) (w : Phase) : Phase :=
  (w.1 + τ • w.2 + q.1, w.2 + q.2)

/-- The inverse shear undoes `shearPt`. -/
theorem shearInv_shearPt (τ : ℝ) (q : Pos × Pos) (z : Phase) :
    shearInv τ q (shearPt τ q z) = z := by
  unfold shearInv shearPt
  refine Prod.ext ?_ ?_
  · dsimp only
    abel
  · dsimp only
    abel

/-- The inverse shear commutes with translation by a period in position. -/
theorem shearInv_add_period (τ : ℝ) (q : Pos × Pos) (y : Pos) (w : Phase) :
    shearInv τ q (w.1 + y, w.2) = ((shearInv τ q w).1 + y, (shearInv τ q w).2) := by
  unfold shearInv
  refine Prod.ext ?_ ?_
  · dsimp only
    abel
  · rfl

/-- Joint measurability of the inverse shear. -/
theorem measurable_shearInv_pair (τ : ℝ) :
    Measurable (fun p : Phase × (Pos × Pos) => shearInv τ p.2 p.1) := by
  unfold shearInv
  fun_prop

/-- Shear substitution on the domain for a fixed `q`: `∫_Ω k(S z) g(z) = ∫_Ω k(w) g(T w)`
for a periodic bounded-in-`g` function `g`. -/
theorem setIntegral_shear_mul (G : Geometry) (τ : ℝ) (q : Pos × Pos) {k : Phase → ℝ}
    (hk : Measurable k) (hkper : ∀ y ∈ G.periods, ∀ w : Phase, k (w.1 + y, w.2) = k w)
    (hki : Integrable k (volume.restrict G.domain))
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ∫ z in G.domain, k (shearPt τ q z) * g z = ∫ w in G.domain, k w * g (shearInv τ q w) := by
  have hsm : Measurable (fun w : Phase => shearInv τ q w) := by
    unfold shearInv
    fun_prop
  have hF : Measurable (fun w : Phase => k w * g (shearInv τ q w)) := hk.mul (hg.comp hsm)
  have hFi : Integrable (fun w : Phase => k w * g (shearInv τ q w)) (volume.restrict G.domain) := by
    refine Integrable.mono' (hki.norm.const_mul C0) hF.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_mul]
    have h1 : ‖g (shearInv τ q w)‖ ≤ C0 := by
      rw [Real.norm_eq_abs]
      exact hC0 _
    calc ‖k w‖ * ‖g (shearInv τ q w)‖ ≤ ‖k w‖ * C0 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = C0 * ‖k w‖ := mul_comm _ _
  have hper' : ∀ y ∈ G.periods, ∀ w : Phase,
      (fun w : Phase => k w * g (shearInv τ q w)) (w.1 + y, w.2)
        = (fun w : Phase => k w * g (shearInv τ q w)) w := by
    intro y hy w
    simp only [hkper y hy w, shearInv_add_period, hgper y hy]
  have hsub := integral_shear_domain G τ q (F := fun w : Phase => k w * g (shearInv τ q w))
    hF hper' hFi
  simp only [shearInv_shearPt] at hsub
  exact hsub

/-- The kernel `gam σ τ` is integrable on `Pos × Pos` for every `τ > 0`. -/
theorem gam_integrable_gen {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : Integrable (gam σ τ) := by
  have hint := integrable_shift_prod (integrable_gamA hσ hτ) (by unfold gamA; fun_prop)
    (integrable_gamB hσ hτ) (by unfold gamB; fun_prop) (fun b => (τ / 2) • b) (by fun_prop)
  have e : gam σ τ = fun q : Pos × Pos => gamA σ τ (q.1 - (τ / 2) • q.2) * gamB σ τ q.2 :=
    funext (gam_eq σ τ)
  rw [e]
  exact hint

/-- `gam σ τ q ‖q.1 - (τ/2) q.2‖` is integrable. -/
theorem gam_norm_mul_integrable {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Integrable (fun q : Pos × Pos => gam σ τ q * ‖q.1 - (τ / 2) • q.2‖) := by
  have hgA : Measurable (gamA σ τ) := by
    unfold gamA
    fun_prop
  have hpos : τ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  have hf1 : Integrable (fun x : Pos => ‖x‖ * gamA σ τ x) := by
    refine ((integrable_momA hσ hτ 1).const_mul (τ ^ (3 / 2 : ℝ))).congr
      (Eventually.of_forall fun x => ?_)
    simp only [momA, pow_one]
    field_simp
  have hint := integrable_shift_prod hf1 (measurable_norm.mul hgA) (integrable_gamB hσ hτ)
    (by unfold gamB; fun_prop) (fun b => (τ / 2) • b) (by fun_prop)
  refine hint.congr (Eventually.of_forall fun q => ?_)
  simp only [gam_eq]
  ring

/-- `gam σ τ q ‖q.2‖` is integrable. -/
theorem gam_norm_snd_integrable {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Integrable (fun q : Pos × Pos => gam σ τ q * ‖q.2‖) := by
  have hpos : τ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  have hf2 : Integrable (fun y : Pos => ‖y‖ * jb y ^ 4 * gamB σ τ y) := by
    refine ((integrable_momB hσ hτ 1).const_mul (τ ^ (1 / 2 : ℝ))).congr
      (Eventually.of_forall fun y => ?_)
    simp only [momB, pow_one]
    field_simp
  have hint := integrable_shift_prod (integrable_gamA hσ hτ) (by unfold gamA; fun_prop) hf2
    (by unfold gamB jb; fun_prop) (fun b => (τ / 2) • b) (by fun_prop)
  refine Integrable.mono' hint
    ((gam_measurable σ τ).mul (measurable_norm.comp measurable_snd)).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  show ‖gam σ τ q * ‖q.2‖‖ ≤ gamA σ τ (q.1 - (τ / 2) • q.2) * (‖q.2‖ * jb q.2 ^ 4 * gamB σ τ q.2)
  have hA := gamA_nonneg hσ hτ (q.1 - (τ / 2) • q.2)
  have hB := gamB_nonneg hσ hτ q.2
  have hj : (1 : ℝ) ≤ jb q.2 ^ 4 := one_le_pow₀ (jb_one_le q.2)
  have key : ‖q.2‖ * 1 * gamB σ τ q.2 ≤ ‖q.2‖ * jb q.2 ^ 4 * gamB σ τ q.2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (norm_nonneg _)) hB
  rw [Real.norm_of_nonneg (mul_nonneg (gam_nonneg σ τ hσ hτ q) (norm_nonneg _)), gam_eq]
  calc gamA σ τ (q.1 - (τ / 2) • q.2) * gamB σ τ q.2 * ‖q.2‖
      = gamA σ τ (q.1 - (τ / 2) • q.2) * (‖q.2‖ * 1 * gamB σ τ q.2) := by ring
    _ ≤ gamA σ τ (q.1 - (τ / 2) • q.2) * (‖q.2‖ * jb q.2 ^ 4 * gamB σ τ q.2) :=
        mul_le_mul_of_nonneg_left key hA

/-- The kernel `‖gamD σ τ‖` is integrable on `Pos × Pos` for every `τ > 0`. -/
theorem gamD_norm_integrable {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Integrable (fun q : Pos × Pos => ‖gamD σ τ q‖) := by
  have hsum := ((gam_norm_mul_integrable hσ hτ).const_mul (3 / (σ * τ ^ 2))).add
    ((gam_norm_snd_integrable hσ hτ).const_mul (1 / (2 * σ * τ)))
  refine Integrable.mono' hsum (gamD_measurable σ τ).norm.aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine le_of_le_of_eq (gamD_norm_le σ τ hσ hτ q) ?_
  ring

/-- Pairing of the free kinetic semigroup `S_τ` with a bounded periodic function, by Fubini and the shear change of variables. -/
theorem Sfree_pairing (G : Geometry) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {h : Phase → ℝ}
    (hh : Measurable h)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) (hfin : ∫⁻ z in G.domain, ‖h z‖ₑ < ⊤)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ∫ z in G.domain, Sfree σ τ h z * g z = ∫ z in G.domain, h z * Pfree σ τ g z := by
  have hC0nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
  have hhi : Integrable h (volume.restrict G.domain) := ⟨hh.aestronglyMeasurable, hfin⟩
  have hκi : Integrable (fun q : Pos × Pos => C0 * gam σ τ q) :=
    (gam_integrable_gen hσ hτ).const_mul C0
  have hκm : Measurable (fun q : Pos × Pos => C0 * gam σ τ q) :=
    (gam_measurable σ τ).const_mul C0
  have hκ0 : ∀ q : Pos × Pos, 0 ≤ C0 * gam σ τ q :=
    fun q => mul_nonneg hC0nn (gam_nonneg σ τ hσ hτ q)
  have hP : ∀ z : Phase, Pfree σ τ g z = ∫ q : Pos × Pos, gam σ τ q * g (shearInv τ q z) := by
    intro z
    unfold Pfree shearInv
    rw [if_pos hτ]
  have hg' : ∀ z : Phase, ‖g z‖ ≤ C0 := fun z => by
    rw [Real.norm_eq_abs]
    exact hC0 z
  -- first Fubini integrand
  have hΦ1m : Measurable (fun p : Phase × (Pos × Pos) =>
      gam σ τ p.2 * (h (shearPt τ p.2 p.1) * g p.1)) :=
    ((gam_measurable σ τ).comp measurable_snd).mul
      ((hh.comp (measurable_shearPt_pair τ)).mul (hg.comp measurable_fst))
  have hΦ1b : ∀ (z : Phase) (q : Pos × Pos),
      ‖gam σ τ q * (h (shearPt τ q z) * g z)‖ ≤ (C0 * gam σ τ q) * ‖h (shearPt τ q z)‖ := by
    intro z q
    have hgam := gam_nonneg σ τ hσ hτ q
    rw [norm_mul, norm_mul, Real.norm_eq_abs (gam σ τ q), abs_of_nonneg hgam]
    calc gam σ τ q * (‖h (shearPt τ q z)‖ * ‖g z‖)
        ≤ gam σ τ q * (‖h (shearPt τ q z)‖ * C0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg' z) (norm_nonneg _)) hgam
      _ = (C0 * gam σ τ q) * ‖h (shearPt τ q z)‖ := by ring
  have hB1i : ∀ q : Pos × Pos,
      ∫⁻ z in G.domain, ENNReal.ofReal ‖h (shearPt τ q z)‖ ≤ ∫⁻ z in G.domain, ‖h z‖ₑ := by
    intro q
    simp_rw [ofReal_norm_eq_enorm_real]
    exact (lintegral_shear_domain G τ q (F := fun w => ‖h w‖ₑ) hh.enorm
      (fun y hy w => by simp only [hper y hy w])).le
  have hΦ1 := integrable_fubini_domain G hκ0 hκi hκm
    (Φ := fun z q => gam σ τ q * (h (shearPt τ q z) * g z))
    (B := fun z q => ‖h (shearPt τ q z)‖) hΦ1m
    (hh.comp (measurable_shearPt_pair τ)).norm (fun z q => norm_nonneg _) hΦ1b hfin hB1i
  -- second Fubini integrand
  have hΦ2m : Measurable (fun p : Phase × (Pos × Pos) =>
      h p.1 * (gam σ τ p.2 * g (shearInv τ p.2 p.1))) :=
    (hh.comp measurable_fst).mul
      (((gam_measurable σ τ).comp measurable_snd).mul (hg.comp (measurable_shearInv_pair τ)))
  have hΦ2b : ∀ (z : Phase) (q : Pos × Pos),
      ‖h z * (gam σ τ q * g (shearInv τ q z))‖ ≤ (C0 * gam σ τ q) * ‖h z‖ := by
    intro z q
    have hgam := gam_nonneg σ τ hσ hτ q
    rw [norm_mul, norm_mul, Real.norm_eq_abs (gam σ τ q), abs_of_nonneg hgam]
    calc ‖h z‖ * (gam σ τ q * ‖g (shearInv τ q z)‖)
        ≤ ‖h z‖ * (gam σ τ q * C0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg' _) hgam) (norm_nonneg _)
      _ = (C0 * gam σ τ q) * ‖h z‖ := by ring
  have hB2i : ∀ q : Pos × Pos, ∫⁻ z in G.domain, ENNReal.ofReal ‖h z‖ ≤ ∫⁻ z in G.domain, ‖h z‖ₑ :=
    fun q => le_of_eq (lintegral_congr fun z => ofReal_norm_eq_enorm_real _)
  have hΦ2 := integrable_fubini_domain G hκ0 hκi hκm
    (Φ := fun z q => h z * (gam σ τ q * g (shearInv τ q z)))
    (B := fun z _ => ‖h z‖) hΦ2m
    (hh.comp measurable_fst).norm (fun z q => norm_nonneg _) hΦ2b hfin hB2i
  have hstep : ∀ q : Pos × Pos,
      ∫ z in G.domain, gam σ τ q * (h (shearPt τ q z) * g z)
        = ∫ z in G.domain, h z * (gam σ τ q * g (shearInv τ q z)) := by
    intro q
    rw [integral_const_mul, setIntegral_shear_mul G τ q hh hper hhi hg hC0 hgper,
      ← integral_const_mul]
    congr 1
    funext z
    ring
  calc ∫ z in G.domain, Sfree σ τ h z * g z
      = ∫ z in G.domain, ∫ q : Pos × Pos, gam σ τ q * (h (shearPt τ q z) * g z) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [Sfree_eq σ τ hτ, ← integral_mul_const]
        congr 1
        funext q
        ring
    _ = ∫ q : Pos × Pos, ∫ z in G.domain, gam σ τ q * (h (shearPt τ q z) * g z) :=
        integral_integral_swap (f := fun z q => gam σ τ q * (h (shearPt τ q z) * g z)) hΦ1
    _ = ∫ q : Pos × Pos, ∫ z in G.domain, h z * (gam σ τ q * g (shearInv τ q z)) := by
        congr 1
        funext q
        exact hstep q
    _ = ∫ z in G.domain, ∫ q : Pos × Pos, h z * (gam σ τ q * g (shearInv τ q z)) :=
        (integral_integral_swap (f := fun z q => h z * (gam σ τ q * g (shearInv τ q z))) hΦ2).symm
    _ = ∫ z in G.domain, h z * Pfree σ τ g z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [hP z, ← integral_const_mul]

/-- Pairing of `S_τ ∇_v ·` with a bounded periodic function, expressed through the gradient of `P_τ`. -/
theorem SdivV_pairing (G : Geometry) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {F : Phase → Pos}
    (hF : Measurable F)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, F (z.1 + y, z.2) = F z) (hfin : ∫⁻ z in G.domain, ‖F z‖ₑ < ⊤)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ∫ z in G.domain, SdivV σ τ F z * g z
      = -∫ z in G.domain, inner ℝ (F z) (gradient (fun v => Pfree σ τ g (z.1, v)) z.2) := by
  have hC0nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
  have hg' : ∀ z : Phase, ‖g z‖ ≤ C0 := fun z => by
    rw [Real.norm_eq_abs]
    exact hC0 z
  have hFi : Integrable F (volume.restrict G.domain) := ⟨hF.aestronglyMeasurable, hfin⟩
  have hκi : Integrable (fun q : Pos × Pos => C0 * ‖gamD σ τ q‖) :=
    (gamD_norm_integrable hσ hτ).const_mul C0
  have hκm : Measurable (fun q : Pos × Pos => C0 * ‖gamD σ τ q‖) :=
    (gamD_measurable σ τ).norm.const_mul C0
  have hκ0 : ∀ q : Pos × Pos, 0 ≤ C0 * ‖gamD σ τ q‖ :=
    fun q => mul_nonneg hC0nn (norm_nonneg _)
  -- first Fubini integrand
  have hΦ1m : Measurable (fun p : Phase × (Pos × Pos) =>
      inner ℝ (gamD σ τ p.2) (F (shearPt τ p.2 p.1)) * g p.1) :=
    (Measurable.inner ((gamD_measurable σ τ).comp measurable_snd)
      (hF.comp (measurable_shearPt_pair τ))).mul (hg.comp measurable_fst)
  have hΦ1b : ∀ (z : Phase) (q : Pos × Pos),
      ‖inner ℝ (gamD σ τ q) (F (shearPt τ q z)) * g z‖ ≤ (C0 * ‖gamD σ τ q‖) * ‖F (shearPt τ q z)‖ := by
    intro z q
    rw [norm_mul]
    calc ‖inner ℝ (gamD σ τ q) (F (shearPt τ q z))‖ * ‖g z‖
        ≤ (‖gamD σ τ q‖ * ‖F (shearPt τ q z)‖) * C0 :=
          mul_le_mul (norm_inner_le_norm _ _) (hg' z) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (C0 * ‖gamD σ τ q‖) * ‖F (shearPt τ q z)‖ := by ring
  have hB1i : ∀ q : Pos × Pos,
      ∫⁻ z in G.domain, ENNReal.ofReal ‖F (shearPt τ q z)‖ ≤ ∫⁻ z in G.domain, ‖F z‖ₑ := by
    intro q
    simp_rw [ofReal_norm_eq_enorm_gen]
    exact (lintegral_shear_domain G τ q (F := fun w => ‖F w‖ₑ) hF.enorm
      (fun y hy w => by simp only [hper y hy w])).le
  have hΦ1 := integrable_fubini_domain G hκ0 hκi hκm
    (Φ := fun z q => inner ℝ (gamD σ τ q) (F (shearPt τ q z)) * g z)
    (B := fun z q => ‖F (shearPt τ q z)‖) hΦ1m
    (hF.comp (measurable_shearPt_pair τ)).norm (fun z q => norm_nonneg _) hΦ1b hfin hB1i
  -- second Fubini integrand
  have hΦ2m : Measurable (fun p : Phase × (Pos × Pos) =>
      inner ℝ (gamD σ τ p.2) (F p.1) * g (shearInv τ p.2 p.1)) :=
    (Measurable.inner ((gamD_measurable σ τ).comp measurable_snd) (hF.comp measurable_fst)).mul
      (hg.comp (measurable_shearInv_pair τ))
  have hΦ2b : ∀ (z : Phase) (q : Pos × Pos),
      ‖inner ℝ (gamD σ τ q) (F z) * g (shearInv τ q z)‖ ≤ (C0 * ‖gamD σ τ q‖) * ‖F z‖ := by
    intro z q
    rw [norm_mul]
    calc ‖inner ℝ (gamD σ τ q) (F z)‖ * ‖g (shearInv τ q z)‖
        ≤ (‖gamD σ τ q‖ * ‖F z‖) * C0 :=
          mul_le_mul (norm_inner_le_norm _ _) (hg' _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (C0 * ‖gamD σ τ q‖) * ‖F z‖ := by ring
  have hB2i : ∀ q : Pos × Pos, ∫⁻ z in G.domain, ENNReal.ofReal ‖F z‖ ≤ ∫⁻ z in G.domain, ‖F z‖ₑ :=
    fun q => le_of_eq (lintegral_congr fun z => ofReal_norm_eq_enorm_gen _)
  have hΦ2 := integrable_fubini_domain G hκ0 hκi hκm
    (Φ := fun z q => inner ℝ (gamD σ τ q) (F z) * g (shearInv τ q z))
    (B := fun z _ => ‖F z‖) hΦ2m
    (hF.comp measurable_fst).norm (fun z q => norm_nonneg _) hΦ2b hfin hB2i
  have hstep' : ∀ q : Pos × Pos,
      ∫ z in G.domain, inner ℝ (gamD σ τ q) (F (shearPt τ q z)) * g z
        = ∫ z in G.domain, inner ℝ (gamD σ τ q) (F z) * g (shearInv τ q z) := by
    intro q
    have hk : Measurable (fun w : Phase => inner ℝ (gamD σ τ q) (F w)) :=
      measurable_const.inner hF
    have hkper : ∀ y ∈ G.periods, ∀ w : Phase,
        inner ℝ (gamD σ τ q) (F (w.1 + y, w.2)) = inner ℝ (gamD σ τ q) (F w) := fun y hy w => by
      rw [hper y hy w]
    have hki : Integrable (fun w : Phase => inner ℝ (gamD σ τ q) (F w)) (volume.restrict G.domain) :=
      Integrable.mono' (hFi.norm.const_mul ‖gamD σ τ q‖) hk.aestronglyMeasurable
        (Eventually.of_forall fun w => norm_inner_le_norm _ _)
    exact setIntegral_shear_mul G τ q hk hkper hki hg hC0 hgper
  have hgrad : ∀ z : Phase, gradient (fun v => Pfree σ τ g (z.1, v)) z.2
      = -∫ q : Pos × Pos, g (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD σ τ q := fun z =>
    (Pfree_hasGradientAt σ τ hσ hτ hg hC0 z.1 z.2).gradient
  have hint : ∀ z : Phase, Integrable
      (fun q : Pos × Pos => g (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD σ τ q) := by
    intro z
    have hm : Measurable (fun q : Pos × Pos => g (z.1 + τ • z.2 + q.1, z.2 + q.2)) :=
      hg.comp (by fun_prop)
    refine Integrable.mono' ((gamD_norm_integrable hσ hτ).const_mul C0)
      (hm.smul (gamD_measurable σ τ)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC0 _) (norm_nonneg _)
  calc ∫ z in G.domain, SdivV σ τ F z * g z
      = ∫ z in G.domain, ∫ q : Pos × Pos, inner ℝ (gamD σ τ q) (F (shearPt τ q z)) * g z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        unfold SdivV shearOpD
        rw [← integral_mul_const]
    _ = ∫ q : Pos × Pos, ∫ z in G.domain, inner ℝ (gamD σ τ q) (F (shearPt τ q z)) * g z :=
        integral_integral_swap (f := fun z q => inner ℝ (gamD σ τ q) (F (shearPt τ q z)) * g z) hΦ1
    _ = ∫ q : Pos × Pos, ∫ z in G.domain, inner ℝ (gamD σ τ q) (F z) * g (shearInv τ q z) := by
        congr 1
        funext q
        exact hstep' q
    _ = ∫ z in G.domain, ∫ q : Pos × Pos, inner ℝ (gamD σ τ q) (F z) * g (shearInv τ q z) :=
        (integral_integral_swap (f := fun z q => inner ℝ (gamD σ τ q) (F z) * g (shearInv τ q z)) hΦ2).symm
    _ = -∫ z in G.domain, inner ℝ (F z) (gradient (fun v => Pfree σ τ g (z.1, v)) z.2) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [hgrad z, inner_neg_right, neg_neg, ← integral_inner (hint z) (F z)]
        congr 1
        funext q
        rw [real_inner_smul_right, real_inner_comm (gamD σ τ q) (F z)]
        simp only [shearInv]
        ring

/-! ## Time continuity of the backward operators: scaling to a fixed Gaussian -/

/-- The weight `‖x‖ gamA σ τ x` is integrable. -/
theorem integrable_norm_gamA {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Integrable (fun x : Pos => ‖x‖ * gamA σ τ x) := by
  have hpos : τ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  refine ((integrable_momA hσ hτ 1).const_mul (τ ^ (3 / 2 : ℝ))).congr
    (Eventually.of_forall fun x => ?_)
  simp only [momA, pow_one]
  field_simp

/-- The weight `‖y‖ gamB σ τ y` is integrable. -/
theorem integrable_norm_gamB {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Integrable (fun y : Pos => ‖y‖ * gamB σ τ y) := by
  have hpos : τ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  have hf2 : Integrable (fun y : Pos => ‖y‖ * jb y ^ 4 * gamB σ τ y) := by
    refine ((integrable_momB hσ hτ 1).const_mul (τ ^ (1 / 2 : ℝ))).congr
      (Eventually.of_forall fun y => ?_)
    simp only [momB, pow_one]
    field_simp
  have hgB : Measurable (gamB σ τ) := by
    unfold gamB
    fun_prop
  refine Integrable.mono' hf2 (measurable_norm.mul hgB).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hj : (1 : ℝ) ≤ jb y ^ 4 := one_le_pow₀ (jb_one_le y)
  have hB := gamB_nonneg hσ hτ y
  show ‖‖y‖ * gamB σ τ y‖ ≤ ‖y‖ * jb y ^ 4 * gamB σ τ y
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hB)]
  calc ‖y‖ * gamB σ τ y = ‖y‖ * 1 * gamB σ τ y := by ring
    _ ≤ ‖y‖ * jb y ^ 4 * gamB σ τ y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (norm_nonneg _)) hB

/-- Positive powers of `τ` in terms of `s = τ^{1/2}`. -/
theorem rpow_half_facts {τ : ℝ} (hτ : 0 < τ) :
    ∃ s : ℝ, 0 < s ∧ τ ^ (1 / 2 : ℝ) = s ∧ τ = s ^ 2 ∧ τ ^ (3 / 2 : ℝ) = s ^ 3 ∧
      τ ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
  refine ⟨τ ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hτ _, rfl, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  · rw [Real.rpow_neg hτ.le]

/-- The vector identity behind the gradient formula. -/
theorem key_vec_scale {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (y w : Pos) :
    (3 / (σ * τ ^ 2)) • (τ ^ (3 / 2 : ℝ) • y) + (1 / (2 * σ * τ)) • (τ ^ (1 / 2 : ℝ) • w)
      = τ ^ (-(1 / 2 : ℝ)) • ((3 / σ) • y + (1 / (2 * σ)) • w) := by
  obtain ⟨s, hs0, hs, hτs, h32, hm12⟩ := rpow_half_facts hτ
  have hσ' : σ ≠ 0 := hσ.ne'
  have hs' : s ≠ 0 := hs0.ne'
  have e1 : 3 / (σ * τ ^ 2) * τ ^ (3 / 2 : ℝ) = τ ^ (-(1 / 2 : ℝ)) * (3 / σ) := by
    rw [h32, hm12, hτs]
    field_simp
  have e2 : 1 / (2 * σ * τ) * τ ^ (1 / 2 : ℝ) = τ ^ (-(1 / 2 : ℝ)) * (1 / (2 * σ)) := by
    rw [hs, hm12, hτs]
    field_simp
  rw [smul_smul, smul_smul, e1, e2]
  module

/-- Vector-valued scaling identity for the first Gaussian factor. -/
theorem integral_gamA_scale_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : Pos → E) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ∫ x, gamA σ τ x • G x = ∫ y, gamA σ 1 y • G ((τ ^ (3 / 2 : ℝ)) • y) := by
  have key := Measure.integral_comp_smul (volume : Measure Pos) (fun x => gamA σ τ x • G x)
    (τ ^ (3 / 2 : ℝ))
  simp only [finrank_euclideanSpace, Fintype.card_fin] at key
  have hR3 : (τ ^ (3 / 2 : ℝ)) ^ 3 = τ ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  have hinv : |((τ ^ (3 / 2 : ℝ)) ^ 3)⁻¹| = τ ^ (-(9 : ℝ) / 2) := by
    rw [hR3, abs_of_pos (by positivity), ← Real.rpow_neg hτ.le]
    norm_num
  rw [hinv] at key
  have hc : τ ^ (-(9 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  have hL : ∫ y, gamA σ τ ((τ ^ (3 / 2 : ℝ)) • y) • G ((τ ^ (3 / 2 : ℝ)) • y)
      = τ ^ (-(9 : ℝ) / 2) • ∫ y, gamA σ 1 y • G ((τ ^ (3 / 2 : ℝ)) • y) := by
    rw [← integral_smul]
    congr 1
    funext y
    rw [gamA_scale hσ hτ y, smul_smul]
  have key3 : τ ^ (-(9 : ℝ) / 2) • ∫ y, gamA σ 1 y • G ((τ ^ (3 / 2 : ℝ)) • y)
      = τ ^ (-(9 : ℝ) / 2) • ∫ x, gamA σ τ x • G x := by
    rw [← hL]
    exact key
  exact (smul_right_injective E hc key3).symm

/-- Vector-valued scaling identity for the second Gaussian factor. -/
theorem integral_gamB_scale_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (H : Pos → E) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ∫ b, gamB σ τ b • H b = ∫ w, gamB σ 1 w • H ((τ ^ (1 / 2 : ℝ)) • w) := by
  have key := Measure.integral_comp_smul (volume : Measure Pos) (fun b => gamB σ τ b • H b)
    (τ ^ (1 / 2 : ℝ))
  simp only [finrank_euclideanSpace, Fintype.card_fin] at key
  have hR3 : (τ ^ (1 / 2 : ℝ)) ^ 3 = τ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  have hinv : |((τ ^ (1 / 2 : ℝ)) ^ 3)⁻¹| = τ ^ (-(3 : ℝ) / 2) := by
    rw [hR3, abs_of_pos (by positivity), ← Real.rpow_neg hτ.le]
    norm_num
  rw [hinv] at key
  have hc : τ ^ (-(3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  have hL : ∫ w, gamB σ τ ((τ ^ (1 / 2 : ℝ)) • w) • H ((τ ^ (1 / 2 : ℝ)) • w)
      = τ ^ (-(3 : ℝ) / 2) • ∫ w, gamB σ 1 w • H ((τ ^ (1 / 2 : ℝ)) • w) := by
    rw [← integral_smul]
    congr 1
    funext w
    rw [gamB_scale hσ hτ w, smul_smul]
  have key3 : τ ^ (-(3 : ℝ) / 2) • ∫ w, gamB σ 1 w • H ((τ ^ (1 / 2 : ℝ)) • w)
      = τ ^ (-(3 : ℝ) / 2) • ∫ b, gamB σ τ b • H b := by
    rw [← hL]
    exact key
  exact (smul_right_injective E hc key3).symm

/-- The scaled shear point for `q = (w, y)`: `(τ^{3/2} y + (τ/2) τ^{1/2} w, τ^{1/2} w)`. -/
noncomputable def scl (τ : ℝ) (q : Pos × Pos) : Pos × Pos :=
  (τ ^ (3 / 2 : ℝ) • q.2 + (τ / 2) • (τ ^ (1 / 2 : ℝ) • q.1), τ ^ (1 / 2 : ℝ) • q.1)

/-- Scaling identity: the shear integral against `gam σ τ` is a fixed Gaussian integral. -/
theorem gam_smul_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {Φ : Pos × Pos → E}
    (hI : Integrable (fun q : Pos × Pos => gam σ τ q • Φ q))
    (hJ : Integrable (fun q : Pos × Pos => (gamB σ 1 q.1 * gamA σ 1 q.2) • Φ (scl τ q))) :
    ∫ q, gam σ τ q • Φ q = ∫ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) • Φ (scl τ q) := by
  have hL1 : ∀ b : Pos, ∫ a : Pos, gam σ τ (a, b) • Φ (a, b)
      = gamB σ τ b • ∫ y : Pos, gamA σ 1 y • Φ ((τ ^ (3 / 2 : ℝ)) • y + (τ / 2) • b, b) := by
    intro b
    have e1 : ∀ a : Pos, gam σ τ (a, b) • Φ (a, b)
        = gamB σ τ b • (gamA σ τ (a - (τ / 2) • b) • Φ (a, b)) := by
      intro a
      rw [show gam σ τ (a, b) = gamA σ τ (a - (τ / 2) • b) * gamB σ τ b from gam_eq σ τ (a, b),
        mul_comm, mul_smul]
    simp_rw [e1]
    rw [integral_smul]
    congr 1
    have hsh := integral_add_right_eq_self (μ := (volume : Measure Pos))
      (fun a : Pos => gamA σ τ (a - (τ / 2) • b) • Φ (a, b)) ((τ / 2) • b)
    simp only [add_sub_cancel_right] at hsh
    rw [← hsh]
    exact integral_gamA_scale_vec (fun x => Φ (x + (τ / 2) • b, b)) hσ hτ
  have hL2 : ∫ b : Pos, ∫ a : Pos, gam σ τ (a, b) • Φ (a, b)
      = ∫ w : Pos, gamB σ 1 w • ∫ y : Pos, gamA σ 1 y • Φ (scl τ (w, y)) := by
    simp_rw [hL1]
    rw [integral_gamB_scale_vec (fun b => ∫ y : Pos, gamA σ 1 y •
      Φ ((τ ^ (3 / 2 : ℝ)) • y + (τ / 2) • b, b)) hσ hτ]
    rfl
  calc ∫ q, gam σ τ q • Φ q
      = ∫ b : Pos, ∫ a : Pos, gam σ τ (a, b) • Φ (a, b) :=
        integral_prod_symm (fun q : Pos × Pos => gam σ τ q • Φ q) hI
    _ = ∫ w : Pos, gamB σ 1 w • ∫ y : Pos, gamA σ 1 y • Φ (scl τ (w, y)) := hL2
    _ = ∫ w : Pos, ∫ y : Pos, (gamB σ 1 w * gamA σ 1 y) • Φ (scl τ (w, y)) := by
        congr 1
        funext w
        rw [← integral_smul]
        congr 1
        funext y
        rw [mul_smul]
    _ = ∫ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) • Φ (scl τ q) :=
        (integral_prod (fun q : Pos × Pos => (gamB σ 1 q.1 * gamA σ 1 q.2) • Φ (scl τ q)) hJ).symm

/-- The vector field `K(w,y) = (3/σ) y + (1/(2σ)) w` (independent of `τ`). -/
noncomputable def Kv (σ : ℝ) (q : Pos × Pos) : Pos := (3 / σ) • q.2 + (1 / (2 * σ)) • q.1

/-- Norm bound for the vector field `Kv`. -/
theorem Kv_norm_le {σ : ℝ} (hσ : 0 < σ) (q : Pos × Pos) :
    ‖Kv σ q‖ ≤ (3 / σ) * ‖q.2‖ + (1 / (2 * σ)) * ‖q.1‖ := by
  unfold Kv
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- Integrability of the uniform majorant of the scaled gradient integrand. -/
theorem bd_integrable {σ : ℝ} (hσ : 0 < σ) {C0 : ℝ} :
    Integrable (fun q : Pos × Pos => C0 * ((3 / σ) * (gamB σ 1 q.1 * (‖q.2‖ * gamA σ 1 q.2))
      + (1 / (2 * σ)) * ((‖q.1‖ * gamB σ 1 q.1) * gamA σ 1 q.2))) := by
  have h1 : Integrable (fun q : Pos × Pos => gamB σ 1 q.1 * (‖q.2‖ * gamA σ 1 q.2)) :=
    Integrable.mul_prod (integrable_gamB hσ one_pos) (integrable_norm_gamA hσ one_pos)
  have h2 : Integrable (fun q : Pos × Pos => (‖q.1‖ * gamB σ 1 q.1) * gamA σ 1 q.2) :=
    Integrable.mul_prod (integrable_norm_gamB hσ one_pos) (integrable_gamA hσ one_pos)
  exact ((h1.const_mul (3 / σ)).add (h2.const_mul (1 / (2 * σ)))).const_mul C0

/-- **Continuity in time of the backward operators** (value and gradient in `v`) on a bounded
continuous function. -/
theorem Pfree_time_continuous {σ : ℝ} (hσ : 0 < σ) {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ}
    (hC0 : ∀ z, |g z| ≤ C0) (z : Phase) : ContinuousOn (fun τ => Pfree σ τ g z) (Ici 0) ∧
      ContinuousOn (fun τ => gradient (fun v => Pfree σ τ g (z.1, v)) z.2) (Ioi 0) := by
  have hC0nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
  have hgm : Measurable g := hg.measurable
  have hgA : Measurable (gamA σ 1) := by
    unfold gamA
    fun_prop
  have hgB : Measurable (gamB σ 1) := by
    unfold gamB
    fun_prop
  have hcI : Integrable (fun q : Pos × Pos => gamB σ 1 q.1 * gamA σ 1 q.2) :=
    Integrable.mul_prod (integrable_gamB hσ one_pos) (integrable_gamA hσ one_pos)
  have hcnn : ∀ q : Pos × Pos, 0 ≤ gamB σ 1 q.1 * gamA σ 1 q.2 := fun q =>
    mul_nonneg (gamB_nonneg hσ one_pos _) (gamA_nonneg hσ one_pos _)
  have hcm : Measurable (fun q : Pos × Pos => gamB σ 1 q.1 * gamA σ 1 q.2) :=
    (hgB.comp measurable_fst).mul (hgA.comp measurable_snd)
  have hr32 : ContinuousOn (fun τ : ℝ => τ ^ (3 / 2 : ℝ)) (Ici 0) :=
    continuousOn_id.rpow_const (fun x _ => Or.inr (by norm_num))
  have hr12 : ContinuousOn (fun τ : ℝ => τ ^ (1 / 2 : ℝ)) (Ici 0) :=
    continuousOn_id.rpow_const (fun x _ => Or.inr (by norm_num))
  have hrinv : ContinuousOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
  have hsclc : ∀ q : Pos × Pos, ContinuousOn (fun τ : ℝ => scl τ q) (Ici 0) := by
    intro q
    unfold scl
    refine ContinuousOn.prodMk ?_ ?_
    · exact (hr32.smul continuousOn_const).add
        ((continuousOn_id.div_const (2 : ℝ)).smul (hr12.smul continuousOn_const))
    · exact hr12.smul continuousOn_const
  have hGc : ∀ q : Pos × Pos, ContinuousOn
      (fun τ : ℝ => g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2)) (Ici 0) := by
    intro q
    refine hg.comp_continuousOn ?_
    refine ContinuousOn.prodMk ?_ ?_
    · exact (continuousOn_const.add (continuousOn_id.smul continuousOn_const)).add
        ((hsclc q).fst)
    · exact continuousOn_const.add (hsclc q).snd
  have hTm : ∀ τ : ℝ, Measurable (fun q : Pos × Pos =>
      g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2)) := by
    intro τ
    refine hgm.comp ?_
    unfold scl
    fun_prop
  -- value: continuity of the scaled integral on `Ici 0`
  have hΨc : ContinuousOn (fun τ : ℝ =>
      ∫ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) *
        g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2)) (Ici 0) := by
    have hbd : Integrable (fun q : Pos × Pos => C0 * (gamB σ 1 q.1 * gamA σ 1 q.2)) :=
      hcI.const_mul C0
    refine continuousOn_of_dominated (bound := fun q : Pos × Pos => C0 * (gamB σ 1 q.1 * gamA σ 1 q.2))
      ?_ ?_ hbd ?_
    · intro τ _
      exact (hcm.mul (hTm τ)).aestronglyMeasurable
    · intro τ _
      refine Eventually.of_forall fun q => ?_
      rw [norm_mul, Real.norm_of_nonneg (hcnn q), Real.norm_eq_abs, mul_comm C0]
      exact mul_le_mul_of_nonneg_left (hC0 _) (hcnn q)
    · exact Eventually.of_forall fun q => ContinuousOn.mul continuousOn_const (hGc q)
  have hVal : EqOn (fun τ => Pfree σ τ g z) (fun τ : ℝ =>
      ∫ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) *
        g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2)) (Ici 0) := by
    intro τ hτ
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hτ) with h0 | hpos
    · subst h0
      have hP0 : Pfree σ 0 g z = g z := by
        unfold Pfree
        rw [if_neg (lt_irrefl 0)]
      have hI0 : ∀ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) *
          g (z.1 + (0 : ℝ) • z.2 + (scl 0 q).1, z.2 + (scl 0 q).2)
            = (gamB σ 1 q.1 * gamA σ 1 q.2) * g z := by
        intro q
        simp [scl, Real.zero_rpow (show (3 / 2 : ℝ) ≠ 0 by norm_num)]
      show Pfree σ 0 g z = ∫ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) *
        g (z.1 + (0 : ℝ) • z.2 + (scl 0 q).1, z.2 + (scl 0 q).2)
      rw [hP0]
      simp_rw [hI0]
      rw [integral_mul_const, Measure.volume_eq_prod, integral_prod_mul,
        gamB_integral hσ one_pos, gamA_integral hσ one_pos]
      simp
    · have hP : Pfree σ τ g z = ∫ q, gam σ τ q * g (z.1 + τ • z.2 + q.1, z.2 + q.2) := by
        unfold Pfree
        rw [if_pos hpos]
      have hTq : Measurable (fun q : Pos × Pos => (z.1 + τ • z.2 + q.1, z.2 + q.2)) := by
        fun_prop
      have hI : Integrable (fun q : Pos × Pos => gam σ τ q •
          g (z.1 + τ • z.2 + q.1, z.2 + q.2)) := by
        refine Integrable.mono' ((gam_integrable_gen hσ hpos).const_mul C0)
          ((gam_measurable σ τ).smul (hgm.comp hTq)).aestronglyMeasurable
          (Eventually.of_forall fun q => ?_)
        rw [norm_smul, Real.norm_of_nonneg (gam_nonneg σ τ hσ hpos q), Real.norm_eq_abs,
          mul_comm C0]
        exact mul_le_mul_of_nonneg_left (hC0 _) (gam_nonneg σ τ hσ hpos q)
      have hJ : Integrable (fun q : Pos × Pos => (gamB σ 1 q.1 * gamA σ 1 q.2) •
          g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2)) := by
        refine Integrable.mono' (hcI.const_mul C0)
          ((hcm.smul (hTm τ))).aestronglyMeasurable
          (Eventually.of_forall fun q => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hcnn q), Real.norm_eq_abs, mul_comm C0]
        exact mul_le_mul_of_nonneg_left (hC0 _) (hcnn q)
      have key := gam_smul_scale (Φ := fun q : Pos × Pos =>
        g (z.1 + τ • z.2 + q.1, z.2 + q.2)) hσ hpos hI hJ
      simp only [smul_eq_mul] at key
      show Pfree σ τ g z = ∫ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) *
        g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2)
      rw [hP]
      exact key
  -- gradient: formula with the fixed kernel `Kv`
  have hKm : Measurable (Kv σ) := by
    unfold Kv
    fun_prop
  have hVint : ∀ τ : ℝ, Integrable (fun q : Pos × Pos =>
      (gamB σ 1 q.1 * gamA σ 1 q.2) • (g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2) • Kv σ q)) := by
    intro τ
    refine Integrable.mono' (bd_integrable hσ (C0 := C0))
      (hcm.smul ((hTm τ).smul hKm)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcnn q)]
    calc (gamB σ 1 q.1 * gamA σ 1 q.2) * (|g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2)|
          * ‖Kv σ q‖)
        ≤ (gamB σ 1 q.1 * gamA σ 1 q.2) * (C0 * ((3 / σ) * ‖q.2‖ + (1 / (2 * σ)) * ‖q.1‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hC0 _) (Kv_norm_le hσ q) (norm_nonneg _) hC0nn)
            (hcnn q)
      _ = C0 * ((3 / σ) * (gamB σ 1 q.1 * (‖q.2‖ * gamA σ 1 q.2))
          + (1 / (2 * σ)) * ((‖q.1‖ * gamB σ 1 q.1) * gamA σ 1 q.2)) := by ring
  have hgradEq : ∀ τ ∈ Ioi (0 : ℝ), gradient (fun v => Pfree σ τ g (z.1, v)) z.2
      = τ ^ (-(1 / 2 : ℝ)) • ∫ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) •
          (g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2) • Kv σ q) := by
    intro τ hτ
    have hpos : 0 < τ := hτ
    rw [(Pfree_hasGradientAt σ τ hσ hpos hgm hC0 z.1 z.2).gradient]
    have hpt : ∀ q : Pos × Pos, g (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD σ τ q
        = gam σ τ q • (-(g (z.1 + τ • z.2 + q.1, z.2 + q.2) •
            ((3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2))) := by
      intro q
      unfold gamD
      module
    have hA : ∀ q : Pos × Pos, (scl τ q).1 - (τ / 2) • (scl τ q).2 = τ ^ (3 / 2 : ℝ) • q.2 := by
      intro q
      unfold scl
      simp only [add_sub_cancel_right]
    have hΦs : ∀ q : Pos × Pos,
        -(g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2) •
            ((3 / (σ * τ ^ 2)) • ((scl τ q).1 - (τ / 2) • (scl τ q).2)
              + (1 / (2 * σ * τ)) • (scl τ q).2))
          = (-(τ ^ (-(1 / 2 : ℝ)))) • (g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2)
              • Kv σ q) := by
      intro q
      have hvec : (3 / (σ * τ ^ 2)) • ((scl τ q).1 - (τ / 2) • (scl τ q).2)
          + (1 / (2 * σ * τ)) • (scl τ q).2 = τ ^ (-(1 / 2 : ℝ)) • Kv σ q := by
        rw [hA q]
        exact key_vec_scale hσ hpos q.2 q.1
      rw [hvec]
      module
    have hGD : Integrable (fun q : Pos × Pos =>
        g (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD σ τ q) := by
      have hTq : Measurable (fun q : Pos × Pos => (z.1 + τ • z.2 + q.1, z.2 + q.2)) := by
        fun_prop
      refine Integrable.mono' ((gamD_norm_integrable hσ hpos).const_mul C0)
        ((hgm.comp hTq).smul (gamD_measurable σ τ)).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC0 _) (norm_nonneg _)
    have hI : Integrable (fun q : Pos × Pos => gam σ τ q • (-(g (z.1 + τ • z.2 + q.1, z.2 + q.2) •
            ((3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2)))) :=
      hGD.congr (Eventually.of_forall fun q => hpt q)
    have hpt2 : ∀ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) • (-(g (z.1 + τ • z.2 + (scl τ q).1,
            z.2 + (scl τ q).2) • ((3 / (σ * τ ^ 2)) • ((scl τ q).1 - (τ / 2) • (scl τ q).2)
              + (1 / (2 * σ * τ)) • (scl τ q).2)))
        = (-(τ ^ (-(1 / 2 : ℝ)))) • ((gamB σ 1 q.1 * gamA σ 1 q.2) •
            (g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2) • Kv σ q)) := by
      intro q
      rw [hΦs q, smul_comm]
    have hJ : Integrable (fun q : Pos × Pos => (gamB σ 1 q.1 * gamA σ 1 q.2) •
        (-(g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2) •
            ((3 / (σ * τ ^ 2)) • ((scl τ q).1 - (τ / 2) • (scl τ q).2)
              + (1 / (2 * σ * τ)) • (scl τ q).2)))) :=
      ((hVint τ).smul (-(τ ^ (-(1 / 2 : ℝ))))).congr
        (Eventually.of_forall fun q => (hpt2 q).symm)
    have hL3 := gam_smul_scale (Φ := fun q : Pos × Pos => -(g (z.1 + τ • z.2 + q.1, z.2 + q.2) •
            ((3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2)))
      hσ hpos hI hJ
    have hLHS : ∫ q : Pos × Pos, g (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD σ τ q
        = ∫ q : Pos × Pos, gam σ τ q • (-(g (z.1 + τ • z.2 + q.1, z.2 + q.2) •
            ((3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2))) :=
      integral_congr_ae (Eventually.of_forall hpt)
    have hR : ∫ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) • (-(g (z.1 + τ • z.2 + (scl τ q).1,
            z.2 + (scl τ q).2) • ((3 / (σ * τ ^ 2)) • ((scl τ q).1 - (τ / 2) • (scl τ q).2)
              + (1 / (2 * σ * τ)) • (scl τ q).2)))
        = ∫ q : Pos × Pos, (-(τ ^ (-(1 / 2 : ℝ)))) • ((gamB σ 1 q.1 * gamA σ 1 q.2) •
            (g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2) • Kv σ q)) :=
      integral_congr_ae (Eventually.of_forall hpt2)
    rw [hLHS, hL3, hR, integral_smul, neg_smul, neg_neg]
  -- continuity of the integral in `τ` on `Ici 0`
  have hIc : ContinuousOn (fun τ : ℝ => ∫ q : Pos × Pos, (gamB σ 1 q.1 * gamA σ 1 q.2) •
      (g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2) • Kv σ q)) (Ici 0) := by
    have hbd2 := bd_integrable hσ (C0 := C0)
    refine continuousOn_of_dominated (bound := fun q : Pos × Pos => C0 * ((3 / σ) *
        (gamB σ 1 q.1 * (‖q.2‖ * gamA σ 1 q.2)) + (1 / (2 * σ)) *
        ((‖q.1‖ * gamB σ 1 q.1) * gamA σ 1 q.2))) ?_ ?_ hbd2 ?_
    · intro τ _
      exact (hVint τ).aestronglyMeasurable
    · intro τ _
      refine Eventually.of_forall fun q => ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcnn q)]
      calc (gamB σ 1 q.1 * gamA σ 1 q.2) * (|g (z.1 + τ • z.2 + (scl τ q).1, z.2 + (scl τ q).2)|
            * ‖Kv σ q‖)
          ≤ (gamB σ 1 q.1 * gamA σ 1 q.2) * (C0 * ((3 / σ) * ‖q.2‖ + (1 / (2 * σ)) * ‖q.1‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hC0 _) (Kv_norm_le hσ q) (norm_nonneg _) hC0nn) (hcnn q)
        _ = C0 * ((3 / σ) * (gamB σ 1 q.1 * (‖q.2‖ * gamA σ 1 q.2))
            + (1 / (2 * σ)) * ((‖q.1‖ * gamB σ 1 q.1) * gamA σ 1 q.2)) := by ring
    · exact Eventually.of_forall fun q =>
        (continuousOn_const : ContinuousOn (fun _ : ℝ => gamB σ 1 q.1 * gamA σ 1 q.2) (Ici 0)).smul
          ((hGc q).smul (continuousOn_const : ContinuousOn (fun _ : ℝ => Kv σ q) (Ici 0)))
  constructor
  · exact hΨc.congr hVal
  · exact (hrinv.smul (hIc.mono Ioi_subset_Ici_self)).congr (fun τ hτ => hgradEq τ hτ)
end VPFPChaos
