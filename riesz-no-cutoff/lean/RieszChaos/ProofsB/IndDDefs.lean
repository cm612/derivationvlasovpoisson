module

public import RieszChaos.ProofsB.IndBPair
public import RieszChaos.ProofsB.IndA0
public import RieszChaos.ProofsB.IndA3
public import RieszChaos.ProofsB.IndS
public import RieszChaos.ProofsB.IndAPi

@[expose] public section

/-!
# Definitions and statements for `eq:independent`, decomposition layer (`IndD`)

Definitions used by the algebra and the bounds of the decomposition of the residual
`B_N(b̄) + N⁻¹ Σ_{i≠j} g_{ij}·Δ_i` (TeX 882-943):

* `ind_g`: the velocity-gradient functional `g(z,z') : Pos →L ℝ`, `w ↦ ∂_{z} p(z,z')(0,w)`;
* `ind_Kin`, `ind_Kout`: the sharp cut `K 1{|x| ≤ b}` and `K 1{|x| > b}` of the Riesz kernel;
* `ind_kin`, `ind_kout`: their centred versions `κ(x,x') = K(x-x') - ∫K(x-y) dμ(y)`;
* copies of `shlP`, `shlHint`, `shlGrad`, of the hypotheses `IndM1`, `IndM2`, `IndM3`, of the
  target `IndTarget` (with `s ∈ Icc 0 T`), and of the outer bound `IndOuter` (proved in
  `IndE*`, taken as a hypothesis by `ind_independent_thm`).

No `sorry` in this file.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The triangular average `p_r` of the shell kernel, started at time `s` (TeX eq:lag). -/
noncomputable def shlP (T h α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) : Phase → Phase → ℝ :=
  micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s

/-- `∫_0^h b_{s+u,r}(Φ z, Φ z') du = h · b̄_r` (TeX eq:lag). -/
noncomputable def shlHint (T h α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : ℝ :=
  ∫ u in (0 : ℝ)..h,
    shellSymmetrisedKernel α χ r f (micClamp T (s + u))
      (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')

/-- The velocity derivative of `p_r(·, zj)` in the first variable, as a norm (TeX `|g_{ij}|`). -/
noncomputable def shlGrad (T h α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (zi zj : Phase) : ℝ :=
  ‖fderiv ℝ (fun w : Pos => shlP T h α χ r f Φ s (position zi, w) zj) (velocity zi)‖

/-- The force kernel `g(z,z') : Pos →L[ℝ] ℝ`, `w ↦ ∂_z p_r(z,z')(0,w)`: the derivative of
`p_r(·,z')` at `z` in the velocity direction (TeX `g_{ij}`). -/
noncomputable def ind_g (T h α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : Pos →L[ℝ] ℝ :=
  (fderiv ℝ (fun y : Phase => shlP T h α χ r f Φ s y z') z).comp
    (ContinuousLinearMap.inr ℝ Pos Pos)

/-- The sharp cut of the Riesz kernel: `K(x) 1{|x| ≤ b}` (TeX `K^in`). -/
noncomputable def ind_Kin (α b : ℝ) (x : Pos) : Pos :=
  if ‖x‖ ≤ b then rieszKernel α x else 0

/-- The complementary sharp cut: `K(x) 1{|x| > b}` (TeX `K^out`). -/
noncomputable def ind_Kout (α b : ℝ) (x : Pos) : Pos :=
  rieszKernel α x - ind_Kin α b x

/-- The centred inner kernel `κ^in(x,x') = K^in(x-x') - ∫ K^in(x-y) dμ(y)`, `μ = vlasovMeasure f s`. -/
noncomputable def ind_kin (α : ℝ) (f : ℝ → Phase → ℝ) (b s : ℝ) (z z'' : Phase) : Pos :=
  ind_Kin α b (position z - position z'') -
    ∫ w : Phase, ind_Kin α b (position z - position w) ∂(vlasovMeasure f s)

/-- The centred outer kernel `κ^out(x,x') = K^out(x-x') - ∫ K^out(x-y) dμ(y)`. -/
noncomputable def ind_kout (α : ℝ) (f : ℝ → Phase → ℝ) (b s : ℝ) (z z'' : Phase) : Pos :=
  ind_Kout α b (position z - position z'') -
    ∫ w : Phase, ind_Kout α b (position z - position w) ∂(vlasovMeasure f s)

/-- Hypothesis M1 (TeX eq:shell): the pointwise bound `|p_r| ≤ C r^{-1+d}` and the two `L²` bounds
`√h r^d` for both variables and for `h b̄`. Copy of the body of `IndADefs.IndM1`. -/
def IndM1 (α T d : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  (∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) T →
        ∀ z z' : Phase, |shlP T h α χ r f Φ s z z'| ≤ C * r ^ (-1 + d)) ∧
  (∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) T →
        (∀ z : Phase, ∫⁻ z', ENNReal.ofReal (shlP T h α χ r f Φ s z z' ^ 2) ∂(vlasovMeasure f s)
            ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d))) ∧
        (∀ z' : Phase, ∫⁻ z, ENNReal.ofReal (shlP T h α χ r f Φ s z z' ^ 2) ∂(vlasovMeasure f s)
            ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d))) ∧
        (∀ z : Phase, ∫⁻ z', ENNReal.ofReal (shlHint T h α χ r f Φ s z z' ^ 2)
            ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d))))

/-- Hypothesis M2 (TeX eq:weighted): the weighted visit bound. Copy of `IndADefs.IndM2`. -/
def IndM2 (α T d : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ r h s u : ℝ, 0 < r → r ≤ h → 0 < h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) T →
      0 ≤ u → u ≤ h → ∀ (ζ : Pos) (zi : Phase),
      ∫⁻ zj, ENNReal.ofReal
          (Set.indicator {zj : Phase | ‖position (Φ (s + u) s zi) - position (Φ (s + u) s zj)‖ ≤ 2 * r}
            (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj)
        ∂(vlasovMeasure f s)
        ≤ ENNReal.ofReal (C * r ^ 3 * (r + u) ^ (-2 + d))

/-- Hypothesis M3 (TeX eq:grad): differentiability, `L¹`, `L²` and weighted gradient bounds.
Copy of `IndADefs.IndM3`. -/
def IndM3 (α T d : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  (∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) T →
        (∀ zi zj : Phase, DifferentiableAt ℝ
            (fun w : Pos => shlP T h α χ r f Φ s (position zi, w) zj) (velocity zi)) ∧
        (∀ zi : Phase, ∫⁻ zj, ENNReal.ofReal (shlGrad T h α χ r f Φ s zi zj)
            ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C * h ^ 2 * r ^ d)) ∧
        (∀ zi : Phase, ∫⁻ zj, ENNReal.ofReal (shlGrad T h α χ r f Φ s zi zj ^ 2)
            ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C ^ 2 * h ^ 3 * r ^ (2 * (-1 + d))))) ∧
  (∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ r h s : ℝ, 0 < r → r ≤ 1 → r ≤ h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) T →
        ∀ (zi : Phase) (ζ : Pos),
        (0 < d → ∫⁻ zj, ENNReal.ofReal (shlGrad T h α χ r f Φ s zi zj *
            ‖rieszKernel α (position zj - ζ)‖) ∂(vlasovMeasure f s)
              ≤ ENNReal.ofReal (C * r ^ d)) ∧
        (d = 0 → ∫⁻ zj, ENNReal.ofReal (shlGrad T h α χ r f Φ s zi zj *
            ‖rieszKernel α (position zj - ζ)‖) ∂(vlasovMeasure f s)
              ≤ ENNReal.ofReal (C * (1 + |Real.log r|))))

/-- **eq:independent (corrected target).** Copy of `IndADefs.ind_independent` with `0 < d`
(not used here) and `s ∈ Icc 0 T`. -/
def IndTarget (α T d : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ S : ℝ → Config N → Config N, IsRieszParticleFlow α S →
      ∀ r h b s : ℝ, 0 < r → r ≤ h → h ≤ h₀ → 0 < b → b ≤ 1 → s ∈ Set.Icc (0 : ℝ) T →
        configL1Norm f s (fun Z : Config N =>
            particleTransportDerivative T S
                (mshPClamp T h (shellSymmetrisedKernel α χ r f) Φ) s Z +
              pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z) ≤
          C * (h ^ (-(1 / 2 : ℝ)) * r ^ d + N * h ^ 2 * r ^ d * b ^ (1 + d) +
            (N : ℝ) ^ (-(1 / 2 : ℝ)) * h ^ (3 / 2 : ℝ) * r ^ (-1 + d) * b ^ (-1 / 2 + d))

/-- **Outer bound (D2's result, taken as hypothesis by the final assembly).** The triple sum
over distinct `i, j, k` of `g_{ij}·κ^out(x_i, x_k)`, normalised by `N⁻²`, is integrable under
`G_s` and has `L¹` norm `≤ C (h^{-1/2} r^d + N^{-1/2} h^{3/2} r^{-1+d} b^{-1/2+d})`. -/
def IndOuter (α T d : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ r h b s : ℝ, 0 < r → r ≤ h → h ≤ h₀ → 0 < b → b ≤ 1 →
      s ∈ Set.Icc (0 : ℝ) T →
      Integrable (fun Z : Config N => ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            ind_g T h α χ r f Φ s (Z i) (Z j) (ind_kout α f b s (Z i) (Z k)) else 0)
        (productLaw f s N) ∧
      ∫ Z : Config N, |((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            ind_g T h α χ r f Φ s (Z i) (Z j) (ind_kout α f b s (Z i) (Z k)) else 0|
        ∂(productLaw f s N) ≤
          C * (h ^ (-(1 / 2 : ℝ)) * r ^ d +
            (N : ℝ) ^ (-(1 / 2 : ℝ)) * h ^ (3 / 2 : ℝ) * r ^ (-1 + d) * b ^ (-1 / 2 + d))

end RieszChaos.ProofsB
