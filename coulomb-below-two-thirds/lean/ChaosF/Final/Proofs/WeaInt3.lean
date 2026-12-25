module

public import ChaosF.Final.Proofs.WeaInt2

/-! # Job W3b, part 3: integrability along the flow of the centred pair sum `weaQ` (prefix `win_`)

Each summand `weaCentred = k - I1 - I2 + I0` along a continuous curve: `k` is continuous (coreForce is continuous);
`I1`, `I2`, `I0` are measurable in the time variable (parametric integrals of jointly continuous integrands) and
bounded uniformly in time (`win_int_bd`, `win_I0_bd`); a measurable bounded function is interval integrable. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The pair kernel bound `|k(z,w)| <= 2K |z.1 - w.1|^-2` for a vector field bounded by `K`. -/
theorem win_kb {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {K : ℝ} {A : Phase → Pos} (hA : ∀ z, ‖A z‖ ≤ K)
    (z w : Phase) :
    |inner ℝ (coreForce ζ ε (z.1 - w.1)) (A z - A w)| ≤ (2 * K) * ‖z.1 - w.1‖ ^ (-2 : ℝ) := by
  have h1 := abs_real_inner_le_norm (coreForce ζ ε (z.1 - w.1)) (A z - A w)
  have h2 := wcb_coreForce_le hζ hε (z.1 - w.1)
  have h3 : ‖A z - A w‖ ≤ 2 * K := by linarith [norm_sub_le (A z) (A w), hA z, hA w]
  calc _ ≤ ‖coreForce ζ ε (z.1 - w.1)‖ * ‖A z - A w‖ := h1
    _ ≤ ‖z.1 - w.1‖ ^ (-2 : ℝ) * (2 * K) :=
        mul_le_mul h2 h3 (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = (2 * K) * ‖z.1 - w.1‖ ^ (-2 : ℝ) := by ring

/-- The swapped pair kernel `(w,z') -> k(w,z')` for the second projection. -/
theorem win_kb2 {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {K : ℝ} {A : Phase → Pos} (hA : ∀ z, ‖A z‖ ≤ K)
    (z w : Phase) :
    |inner ℝ (coreForce ζ ε (w.1 - z.1)) (A w - A z)| ≤ (2 * K) * ‖z.1 - w.1‖ ^ (-2 : ℝ) := by
  have h := win_kb hζ hε hA w z
  rw [norm_sub_rev z.1 w.1]
  exact h

/-- Joint continuity of the second-projection integrand `k(w,z') F(u,w)` in `((u,z'),w)`. -/
theorem win_G2_cont {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {Fq : ℝ × Phase → ℝ} (hFq : Continuous Fq)
    {Ak : ℝ × Phase → Pos} (hAk : Continuous Ak) :
    Continuous (fun p : (ℝ × Phase) × Phase =>
      inner ℝ (coreForce ζ ε (p.2.1 - p.1.2.1)) (Ak (p.1.1, p.2) - Ak (p.1.1, p.1.2)) * Fq (p.1.1, p.2)) := by
  have hcf : Continuous (coreForce ζ ε) := ChaosF.Proofs.cp_core_continuous hζ hε
  have e1 : Continuous fun p : (ℝ × Phase) × Phase => p.1.2.1 := continuous_fst.comp (continuous_snd.comp continuous_fst)
  have e2 : Continuous fun p : (ℝ × Phase) × Phase => p.2.1 := continuous_fst.comp continuous_snd
  have a1 : Continuous fun p : (ℝ × Phase) × Phase => Ak (p.1.1, p.1.2) :=
    hAk.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))
  have a2 : Continuous fun p : (ℝ × Phase) × Phase => Ak (p.1.1, p.2) :=
    hAk.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have f1 : Continuous fun p : (ℝ × Phase) × Phase => Fq (p.1.1, p.2) :=
    hFq.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact (((hcf.comp (e2.sub e1)).inner (a2.sub a1))).mul f1

/-- Joint continuity of the double-projection integrand `k(w,w') F(u,w) F(u,w')` in `((u,w),w')`. -/
theorem win_H_cont {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {Fq : ℝ × Phase → ℝ} (hFq : Continuous Fq)
    {Ak : ℝ × Phase → Pos} (hAk : Continuous Ak) :
    Continuous (fun p : (ℝ × Phase) × Phase =>
      inner ℝ (coreForce ζ ε (p.1.2.1 - p.2.1)) (Ak (p.1.1, p.1.2) - Ak (p.1.1, p.2)) * Fq (p.1.1, p.1.2) *
        Fq (p.1.1, p.2)) := by
  have g := win_G1_cont hζ hε hFq hAk
  have f0 : Continuous fun p : (ℝ × Phase) × Phase => Fq (p.1.1, p.1.2) :=
    hFq.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))
  refine (g.mul f0).congr ?_
  intro p
  simp only [Pi.mul_apply]
  ring

/-- Measurability of a parametric integral along a continuous curve `u ↦ (u, g u)`. -/
theorem win_int_meas_curve {G : (ℝ × Phase) × Phase → ℝ} (hG : Continuous G) {g : ℝ → Phase} (hg : Continuous g) :
    Measurable (fun u : ℝ => ∫ w : Phase, G ((u, g u), w)) :=
  (win_int_meas hG).comp (continuous_id.prodMk hg).measurable

/-- The summand `weaCentred` of `weaQ` along a continuous curve (with a generic core radius `ε`): the pair kernel
is continuous, the two projections and the double projection are measurable and bounded, hence interval integrable. -/
theorem win_Q_ii {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {K C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hK : 0 ≤ K) {Fq : ℝ × Phase → ℝ} (hFq : Continuous Fq) {Ak : ℝ × Phase → Pos} (hAk : Continuous Ak)
    (hFb : ∀ u w, ‖Fq (u, w)‖ ≤ C * (Real.exp (-(c * ‖w.1‖)) * Real.exp (-(c * ‖w.2‖))))
    (hF0 : ∀ u w, 0 ≤ Fq (u, w)) (hF1 : ∀ u, Integrable (fun w => Fq (u, w)) ∧ ∫ w, Fq (u, w) = 1)
    (hAb : ∀ q, ‖Ak q‖ ≤ K) {N : ℕ} {γ : ℝ → Config N} (hγc : Continuous γ) (i j : Fin N) (t : ℝ) :
    IntervalIntegrable (fun u => inner ℝ (coreForce ζ ε ((γ u i).1 - (γ u j).1)) (Ak (u, γ u i) - Ak (u, γ u j))
      - (∫ w : Phase, inner ℝ (coreForce ζ ε ((γ u i).1 - w.1)) (Ak (u, γ u i) - Ak (u, w)) * Fq (u, w))
      - (∫ w : Phase, inner ℝ (coreForce ζ ε (w.1 - (γ u j).1)) (Ak (u, w) - Ak (u, γ u j)) * Fq (u, w))
      + ∫ w : Phase, ∫ w' : Phase, inner ℝ (coreForce ζ ε (w.1 - w'.1)) (Ak (u, w) - Ak (u, w')) * Fq (u, w) *
          Fq (u, w')) volume 0 t := by
  have hγi : ∀ k : Fin N, Continuous fun u => γ u k := fun k => (continuous_apply k).comp hγc
  have hγ1 : ∀ k : Fin N, Continuous fun u => (γ u k).1 := fun k => continuous_fst.comp (hγi k)
  have hcf : Continuous (coreForce ζ ε) := ChaosF.Proofs.cp_core_continuous hζ hε
  have hKK : Continuous fun u => inner ℝ (coreForce ζ ε ((γ u i).1 - (γ u j).1))
      (Ak (u, γ u i) - Ak (u, γ u j)) := by
    have a1 : Continuous fun u => Ak (u, γ u i) := hAk.comp (continuous_id.prodMk (hγi i))
    have a2 : Continuous fun u => Ak (u, γ u j) := hAk.comp (continuous_id.prodMk (hγi j))
    exact (hcf.comp ((hγ1 i).sub (hγ1 j))).inner (a1.sub a2)
  have hI1m : Measurable fun u => ∫ w : Phase, inner ℝ (coreForce ζ ε ((γ u i).1 - w.1))
      (Ak (u, γ u i) - Ak (u, w)) * Fq (u, w) :=
    win_int_meas_curve (win_G1_cont hζ hε hFq hAk) (hγi i)
  have hI2m : Measurable fun u => ∫ w : Phase, inner ℝ (coreForce ζ ε (w.1 - (γ u j).1))
      (Ak (u, w) - Ak (u, γ u j)) * Fq (u, w) :=
    win_int_meas_curve (win_G2_cont hζ hε hFq hAk) (hγi j)
  have hI0m : Measurable fun u => ∫ w : Phase, ∫ w' : Phase, inner ℝ (coreForce ζ ε (w.1 - w'.1))
      (Ak (u, w) - Ak (u, w')) * Fq (u, w) * Fq (u, w') :=
    win_int_meas2 (win_int_meas (win_H_cont hζ hε hFq hAk))
  -- uniform bounds
  have hFm : ∀ u, Measurable fun w : Phase => Fq (u, w) := fun u =>
    (hFq.comp (continuous_const.prodMk continuous_id)).measurable
  have hB1 : ∀ u z, |∫ w : Phase, inner ℝ (coreForce ζ ε (z.1 - w.1)) (Ak (u, z) - Ak (u, w)) * Fq (u, w)| ≤
      (2 * K) * (C * ((4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ∫ v : Pos, Real.exp (-(c * ‖v‖)))) :=
    fun u z => win_int_bd hc hC hK (hFm u) (hFb u) (fun z' w => win_kb hζ hε (fun q => hAb (u, q)) z' w) z
  have hB2 : ∀ u z, |∫ w : Phase, inner ℝ (coreForce ζ ε (w.1 - z.1)) (Ak (u, w) - Ak (u, z)) * Fq (u, w)| ≤
      (2 * K) * (C * ((4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ∫ v : Pos, Real.exp (-(c * ‖v‖)))) :=
    fun u z => win_int_bd hc hC hK (hFm u) (hFb u) (fun z' w => win_kb2 hζ hε (fun q => hAb (u, q)) z' w) z
  have hB0 : ∀ u, |∫ w : Phase, ∫ w' : Phase, inner ℝ (coreForce ζ ε (w.1 - w'.1))
      (Ak (u, w) - Ak (u, w')) * Fq (u, w) * Fq (u, w')| ≤
      (2 * K) * (C * ((4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ∫ v : Pos, Real.exp (-(c * ‖v‖)))) :=
    fun u => win_I0_bd hc hC hK (hFm u) (hFb u) (hF0 u) (hF1 u).1 (hF1 u).2
      (fun w w' => win_kb hζ hε (fun q => hAb (u, q)) w w')
  have hI1i := win_ii hI1m (fun u => hB1 u (γ u i)) 0 t
  have hI2i := win_ii hI2m (fun u => hB2 u (γ u j)) 0 t
  have hI0i := win_ii hI0m hB0 0 t
  exact (((hKK.intervalIntegrable 0 t).sub hI1i).sub hI2i).add hI0i

end ChaosF
