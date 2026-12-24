module

public import ChaosF.Setting.Law
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Part F: three further statements of Section 1 (all `sorry`)

* `main_flux`: the flux correction for the first marginal, `flux:eq` (`Coulomb-739.tex` L11504-11517, proof L11518-11575;
  summary L183-191): `J_N` exists as an `L^1` field with the representation by the two-particle marginal, the equation
  `(∂_t + v·∇_x + E_N·∇_v) g_N = -∇_v·J_N` in distributions on `(0,T) × ℝ⁶`, `∫_0^T ‖J_N‖_1 ≤ C D`,
  `sup_t ‖J_N(t)‖_1 ≤ C (D + p² M/N)`, `D = N^{-1/3}`, `M = q/ε²`;
* `main_core_work`: `corework:bound` (L11466-11485): with probability `≥ 1 - C e^{-cp}`,
  `q ∫_0^T ∑_{i<j, r_ij ≤ ε} F_ij ω_ij dt ≤ C ε` (`F_ij = q |K_ε(x_ij)|`, `ω_ij = min(1, r_ij + |w_ij|)`), and, on the same
  event, for every measurable vector test `A_t` with `‖A_t‖_∞ + Lip(A_t) ≤ 1` the part of
  `q ∫_0^t ∑_{i<j} F_ij n_ij · (A_u(Z_i) - A_u(Z_j)) du` coming from `r_ij ≤ ε` is `≤ C ε` uniformly in `t ≤ T`;
* `main_weak`: Corollary `weak:result` (L11583-11600): `|⟨ν_N(t),φ_t⟩ - ⟨ν_N(0),φ_0⟩ - ∫_0^t ⟨ν_N(u), L_f φ_u⟩ du| ≤ C_φ p/N`
  for all `t ≤ T` with probability `≥ 1 - C_φ e^{-c_φ p}`; the constants depend on `φ` only through the bound `K` of the class `WeakTest`.

Conventions as in `Setting/Law.lean`: no `sSup`, outer measures for the bad events, `ℝ≥0∞` integrals for the `L^1` bounds (no junk
value of a non-integrable Bochner integral), Bochner integrals only of integrable functions (checked in the docstrings).
-/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-! ## The marginals as measures on phase space -/

/-- The law of `Z_1(t)` (first marginal `g_N(t)`), as a measure on `Phase`. -/
noncomputable def firstMarginal {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 0 < N) :
    Measure Phase :=
  (particleLaw (N := N) ζ β f t).map (fun Z : Config N => Z ⟨0, hN⟩)

/-- The law of `(Z_1(t), Z_2(t))` (two-particle marginal `F_N^{(2)}(t)`). -/
noncomputable def pairMarginal {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 1 < N) :
    Measure (Phase × Phase) :=
  (particleLaw (N := N) ζ β f t).map (fun Z : Config N => (Z ⟨0, by omega⟩, Z ⟨1, hN⟩))

/-- `E_N(t,x) = ∫ K(x - y) rho_N(t,y) dy = ∫ K(x - x') dg_N(z')` with the UNCUT kernel `K` (`coulombKernel 1`). -/
noncomputable def fluxField {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 0 < N) (x : Pos) : Pos :=
  ∫ z', CoulombCutoff.coulombKernel 1 (x - z'.1) ∂(firstMarginal (N := N) ζ β f t hN)

/-! ## `flux:eq` -/

/-- The conclusion of `flux:eq` for `N ≥ 2`: there is `J : ℝ → Phase → Pos` (the flux `J_N(t)`), such that

1. for `t ∈ [0,T]`: `J t ∈ L^1`, the uncut kernel is integrable against `g_N(t)` at every `x` (so `E_N` is not junk), and
   `J_N` is the paper's field: for every bounded measurable `ψ`,
   `∫ ψ·J_N(t) = (1-q) ∫ ψ(z_1)·K_ε(x_1 - x_2) dF^{(2)}_N(t) - ∫ ψ(z)·E_N(t,x) dg_N(t)`;
2. the equation `(∂_t + v·∇_x + E_N·∇_v) g_N = -∇_v·J_N` in `𝒟'((0,T)×ℝ⁶)`: for every `C^∞` test `φ` with compact support in
   `(0,T)×ℝ⁶`, `∫_0^T ∫ Dφ dg_N dt + ∫_0^T ∫ ∇_vφ·J_N dz dt = 0`, with `Dφ = ∂_tφ + v·∇_xφ + E_N·∇_vφ`
   (`fderiv φ (t,z) (1,(v,E_N))`) and both time integrands integrable;
3. `∫_0^T ‖J_N(t)‖_1 dt ≤ C D`, `D = N^{-1/3}`;
4. `sup_{t ∈ [0,T]} ‖J_N(t)‖_1 ≤ C (D + p² M/N)`, `M = q/ε²`.
`‖·‖_1` is the `L^1(dz)` norm of the Euclidean norm of the vector (a constant changes only). -/
def FluxConclusion (ζ : ℝ → ℝ) (β T C : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) : Prop :=
  ∃ J : ℝ → Phase → Pos,
    (∀ t ∈ Icc 0 T, Integrable (J t) volume ∧
      (∀ x : Pos, Integrable (fun z' : Phase => CoulombCutoff.coulombKernel 1 (x - z'.1))
        (firstMarginal (N := N) ζ β f t (by omega))) ∧
      ∀ ψ : Phase → Pos, Measurable ψ → (∃ B : ℝ, ∀ z, ‖ψ z‖ ≤ B) →
        ∫ z, inner ℝ (ψ z) (J t z) =
          (1 - (N : ℝ)⁻¹) * (∫ w, inner ℝ (ψ w.1) (coreForce ζ (coreRadius β N) (w.1.1 - w.2.1))
              ∂(pairMarginal (N := N) ζ β f t (by omega))) -
            ∫ z, inner ℝ (ψ z) (fluxField (N := N) ζ β f t (by omega) z.1) ∂(firstMarginal (N := N) ζ β f t (by omega))) ∧
    (∀ φ : ℝ × Phase → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T ×ˢ (univ : Set Phase) →
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) ζ β f t (by omega) z.1))
          ∂(firstMarginal (N := N) ζ β f t (by omega))) (Ioo 0 T) ∧
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) (Ioo 0 T) ∧
      (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) ζ β f t (by omega) z.1))
          ∂(firstMarginal (N := N) ζ β f t (by omega))) +
        (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) = 0) ∧
    (∫⁻ t in Icc 0 T, ∫⁻ z, ‖J t z‖₊ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 3 : ℝ)))) ∧
    (∀ t ∈ Icc 0 T, ∫⁻ z, ‖J t z‖₊ ≤
      ENNReal.ofReal (C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) / N)))

/-- `flux:eq`, same quantifiers as `main_result`. -/
theorem main_flux (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N), FluxConclusion ζ β T C f N hN := by
  sorry

/-! ## `corework:bound` -/

/-- `F_ij = q |K_eps(x_ij)|`, the magnitude of the pair acceleration (L699). -/
noncomputable def pairForce (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ‖coreForce ζ (coreRadius β N) ((Z i).1 - (Z j).1)‖

/-- `omega_ij = min(1, r_ij + |w_ij|)`. -/
noncomputable def pairWeight {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ :=
  min 1 (‖(Z i).1 - (Z j).1‖ + ‖(Z i).2 - (Z j).2‖)

/-- `n_ij = x_ij / r_ij` (`0` if `x_ij = 0`, never used: the integrand is bounded there). -/
noncomputable def pairNormal {N : ℕ} (Z : Config N) (i j : Fin N) : Pos :=
  ‖(Z i).1 - (Z j).1‖⁻¹ • ((Z i).1 - (Z j).1)

/-- Pairs `i < j` in the core `r_ij ≤ ε`, with a summand `s i j`. -/
noncomputable def coreSum {N : ℕ} (β : ℝ) (Z : Config N) (s : Fin N → Fin N → ℝ) : ℝ := by
  classical
  exact ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N =>
      ij.1 < ij.2 ∧ ‖(Z ij.1).1 - (Z ij.2).1‖ ≤ coreRadius β N), s ij.1 ij.2

/-- The good event of `corework:bound` for the trajectory of `Z_0`: the displayed bound and its consequence for the tests
`A` (measurable in `(t,z)`, `‖A_t‖_∞ + Lip(A_t) ≤ 1`: `∃ a L`, `a + L ≤ 1`, `‖A t z‖ ≤ a`, `A t` is `L`-Lipschitz). -/
def CoreWorkGood {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (Z₀ : Config N) : Prop :=
  (ENNReal.ofReal (N : ℝ)⁻¹ * ∫⁻ t in Icc 0 T, ENNReal.ofReal
      (coreSum β (particleFlow ζ β t Z₀) (fun i j =>
        pairForce ζ β (particleFlow ζ β t Z₀) i j * pairWeight (particleFlow ζ β t Z₀) i j)) ≤
      ENNReal.ofReal (C * coreRadius β N)) ∧
  ∀ A : ℝ → Phase → Pos, Measurable (fun p : ℝ × Phase => A p.1 p.2) →
    (∀ t, ∃ a L : ℝ, 0 ≤ a ∧ 0 ≤ L ∧ a + L ≤ 1 ∧ (∀ z, ‖A t z‖ ≤ a) ∧ ∀ z z', ‖A t z - A t z'‖ ≤ L * dist z z') →
    ∀ t ∈ Icc 0 T,
      |(N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..t, coreSum β (particleFlow ζ β u Z₀) (fun i j =>
          pairForce ζ β (particleFlow ζ β u Z₀) i j *
            inner ℝ (pairNormal (particleFlow ζ β u Z₀) i j)
              (A u (particleFlow ζ β u Z₀ i) - A u (particleFlow ζ β u Z₀ j)))| ≤ C * coreRadius β N

/-- `corework:bound` and its consequence: the bad event has probability (outer measure) at most `C e^{-cp}`. -/
theorem main_core_work (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ CoreWorkGood ζ β T C Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  sorry

/-! ## `weak:result` -/

/-- `D_0 φ = ∂_t φ + v·∇_x φ` at `(t,z)`. -/
noncomputable def timeTransport (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z) (1, (z.2, 0))

/-- `∇_v φ_t (x,v)`. -/
noncomputable def velocityGrad (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  gradient (fun v : Pos => φ t (z.1, v)) z.2

/-- `D_v² φ_t (x,v)` as a bilinear map. -/
noncomputable def velocityHessian (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    Pos [×2]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ 2 (fun v : Pos => φ t (z.1, v)) z.2

/-- The class of tests of `weak:result` with the bound `K`: on `(-pad, T+pad)`, `φ_t` has bounded continuous phase derivatives
through order four (including order zero), `φ`, `D_v²φ` have continuous time derivatives, `|D_0φ| ≤ K(1+|v|)` and
`|D_0 D_v²φ| ≤ K`. -/
structure WeakTest (T pad K : ℝ) (φ : ℝ → Phase → ℝ) : Prop where
  K_pos : 0 < K
  smooth_phase : ∀ t ∈ paddedWindow T pad, ContDiff ℝ 4 (φ t)
  bounded : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j (φ t) z‖ ≤ K
  time_C1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase))
  hessian_time_C1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => velocityHessian φ p.1 p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  D0_bound : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, |timeTransport φ t z| ≤ K * (1 + ‖z.2‖)
  D0_hessian_bound : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    ‖fderiv ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2) (t, z) (1, (z.2, 0))‖ ≤ K

/-- `J_{φ,t}(x) = ∫ f_t(x,v) ∇_vφ_t(x,v) dv`. -/
noncomputable def testCurrent (f φ : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ v : Pos, f t (x, v) • velocityGrad φ t (x, v)

/-- `(K * J)(x) = ∫ K(x-y)·J(y) dy`. -/
noncomputable def kernelConvolution (J : Pos → Pos) (x : Pos) : ℝ :=
  ∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) (J y)

/-- `L_f φ = D_0φ + E_t·∇_vφ - K * J_{φ,t}` (L11575-11582). -/
noncomputable def linearisedGenerator (f φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z) - kernelConvolution (testCurrent f φ t) z.1

/-- `⟨ν_N(t), h⟩ = q ∑_i h(Z_i) - ∫ h f_t`, `ν_N = μ_N - f_t`. -/
noncomputable def fluctuationPairing {N : ℕ} (f : ℝ → Phase → ℝ) (t : ℝ) (h : Phase → ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, h (Z i) - ∫ z, h z * f t z

/-- The good event of `weak:result` for the trajectory of `Z_0`. -/
def WeakGood {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (f φ : ℝ → Phase → ℝ) (Z₀ : Config N) : Prop :=
  ∀ t ∈ Icc 0 T,
    |fluctuationPairing f t (φ t) (particleFlow ζ β t Z₀) - fluctuationPairing f 0 (φ 0) Z₀ -
      ∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z₀)| ≤
    C * likelihoodScale N / N

/-- Corollary `weak:result`: constants `C, c` depend on the data and on the bound `K` of the test. -/
theorem main_weak (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK : 0 < K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  sorry

end ChaosF
