module

public import RieszChaos.ProofsB.ZeroSub.Zsp6D
public import RieszChaos.Proofs.BeIdentityE

/-! # zsp_6, part E: the pair identity. The regularised composition of the initial-time term is
split into the linearised composition, which gives `biPL`, and the quadratic kernel
`zspQuad`; the velocity-gradient terms are the `beG`-pairings of the physical kernel. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- **Integral split of the regularised pair terms.** With `Lin` the linearised and `RL` the
regularised kernel, `zPh` symmetric and both slices integrable, the sum of the two regularised
compositions is the linearised compositions plus the quadratic kernel `Q = RL - Lin`. -/
theorem zsp6_pair_split {μ : Measure Phase} (zPh Lin RL : Phase → Phase → ℝ)
    (hsym : ∀ x y, zPh x y = zPh y x)
    (hint1 : ∀ x x', Integrable (fun v => zPh v x' * Lin v x) μ)
    (hint2 : ∀ x x', Integrable (fun v => zPh v x' * RL v x) μ) (x x' : Phase) :
    (∫ v, RL v x * zPh v x' ∂μ) + (∫ v, RL v x' * zPh v x ∂μ) =
      ((∫ v, Lin v x * zPh v x' ∂μ) + ∫ v, zPh x v * Lin v x' ∂μ)
      + ((∫ w, zPh x w * (RL w x' - Lin w x') ∂μ) + ∫ w, (RL w x - Lin w x) * zPh w x' ∂μ) := by
  have hA : ∀ x x' : Phase, (∫ v, RL v x * zPh v x' ∂μ) =
      (∫ v, Lin v x * zPh v x' ∂μ) + ∫ v, (RL v x - Lin v x) * zPh v x' ∂μ := by
    intro x x'
    have e1 : ∫ v, RL v x * zPh v x' ∂μ =
        ∫ v, (zPh v x' * RL v x) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun v => mul_comm _ _)
    have e2 : ∫ v, Lin v x * zPh v x' ∂μ = ∫ v, zPh v x' * Lin v x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun v => mul_comm _ _)
    have e3 : ∫ v, (RL v x - Lin v x) * zPh v x' ∂μ =
        ∫ v, (zPh v x' * RL v x) ∂μ - ∫ v, (zPh v x' * Lin v x) ∂μ := by
      rw [← integral_sub (hint2 x x') (hint1 x x')]
      exact integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)
    rw [e1, e2, e3]
    ring
  have hB : ∀ x x' : Phase, (∫ v, RL v x' * zPh v x ∂μ) =
      (∫ v, zPh x v * Lin v x' ∂μ) + ∫ w, zPh x w * (RL w x' - Lin w x') ∂μ := by
    intro x x'
    have hi1 : Integrable (fun v => zPh v x * Lin v x') μ := hint1 x' x
    have hi2 : Integrable (fun v => zPh v x * RL v x') μ := hint2 x' x
    have hi3 : Integrable (fun v => zPh v x * (RL v x' - Lin v x')) μ :=
      (hi2.sub hi1).congr (Filter.Eventually.of_forall fun v => by simp only [Pi.sub_apply]; ring)
    have s1 : ∫ v, zPh x v * Lin v x' ∂μ = ∫ v, zPh v x * Lin v x' ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun v => by show zPh x v * Lin v x' = zPh v x * Lin v x'; rw [hsym x v])
    have s2 : ∫ w, zPh x w * (RL w x' - Lin w x') ∂μ =
        ∫ w, zPh w x * (RL w x' - Lin w x') ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun w => by show zPh x w * (RL w x' - Lin w x') = zPh w x * (RL w x' - Lin w x'); rw [hsym x w])
    rw [s1, s2, ← integral_add hi1 hi3]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)
  rw [hA x x', hB x x']
  ring

/-- **Per-pair identity.** The initial-time derivative of the pair kernel at the physical points
`x, x'` (in the chain-rule form of `zsp6_pair_deriv`) equals the linearised compositions, the
quadratic kernel and the velocity-gradient pairings of the physical kernel `zPh`. -/
theorem zsp6_pair_final {μs μ0 : Measure Phase} {Ψ Ψ' : Phase → Phase}
    (hmp : MeasurePreserving Ψ μs μ0) (hinv : ∀ u, Ψ' (Ψ u) = u)
    (Lin RL P0 zPh : Phase → Phase → ℝ)
    (hz : zPh = fun v w => P0 (Ψ v) (Ψ w))
    (hKm : Measurable (fun p : Phase × Phase => RL p.1 p.2))
    (hPm : Measurable (fun p : Phase × Phase => P0 p.1 p.2)) (hΨ' : Measurable Ψ')
    (hsymP0 : ∀ x y, P0 x y = P0 y x)
    (hP0C : ContDiff ℝ 1 (fun p : Phase × Phase => P0 p.1 p.2)) (hΨC : ContDiff ℝ 1 Ψ)
    (hint1 : ∀ x x', Integrable (fun v => P0 (Ψ v) (Ψ x') * Lin v x) μs)
    (hint2 : ∀ x x', Integrable (fun v => P0 (Ψ v) (Ψ x') * RL v x) μs)
    (x x' : Phase) (δ δ' : Pos) :
    ((∫ u, RL (Ψ' u) (Ψ' (Ψ x)) * P0 u (Ψ x') ∂μ0)
      + (∫ u, RL (Ψ' u) (Ψ' (Ψ x')) * P0 u (Ψ x) ∂μ0)
      - (RL (Ψ' (Ψ x)) (Ψ' (Ψ x')) + RL (Ψ' (Ψ x')) (Ψ' (Ψ x))))
    + fderiv ℝ (fun p : Phase × Phase => P0 (Ψ p.1) (Ψ p.2)) (x, x')
        ((0, δ), (0, δ'))
    = -(RL x x' + RL x' x)
      + ((∫ w, zPh x w * (RL w x' - Lin w x') ∂μs) + ∫ w, (RL w x - Lin w x) * zPh w x' ∂μs)
      + ((∫ v, Lin v x * zPh v x' ∂μs) + ∫ v, zPh x v * Lin v x' ∂μs)
      + (inner ℝ (beG zPh x x') δ + inner ℝ (beG zPh x' x) δ') := by
  have hG := zsp6_G_transport hmp hinv RL P0 hKm hPm hΨ' x x'
  have hsymz : ∀ a b, zPh a b = zPh b a := by
    intro a b; rw [hz]; exact hsymP0 _ _
  have hS := zsp6_pair_split (μ := μs) zPh Lin RL hsymz
    (fun x1 x2 => by rw [hz]; exact hint1 x1 x2) (fun x1 x2 => by rw [hz]; exact hint2 x1 x2) x x'
  have hQC : ContDiff ℝ 1 (fun p : Phase × Phase => P0 (Ψ p.1) (Ψ p.2)) :=
    hP0C.comp ((hΨC.comp contDiff_fst).prodMk (hΨC.comp contDiff_snd))
  have hQsym : ∀ a b : Phase, (fun a b => P0 (Ψ a) (Ψ b)) a b = (fun a b => P0 (Ψ a) (Ψ b)) b a :=
    fun a b => hsymP0 _ _
  have hgrad := bi_grad_phys (Q := fun a b => P0 (Ψ a) (Ψ b)) hQC hQsym x x' δ δ'
  subst hz
  rw [hG, hgrad]
  beta_reduce at hS ⊢
  linear_combination hS

/-- The gradient pairing of a symmetric `C¹` kernel in the direction of two velocity vectors. -/
theorem zsp6_mism_grad {zPh : Phase → Phase → ℝ} (hQC : ContDiff ℝ 1 (fun p : Phase × Phase => zPh p.1 p.2))
    (hsym : ∀ a b, zPh a b = zPh b a) (x x' : Phase) (e e' : Pos) :
    fderiv ℝ (fun p : Phase × Phase => zPh p.1 p.2) (x, x') ((0, e), (0, e')) =
      inner ℝ (beG zPh x x') e + inner ℝ (beG zPh x' x) e' :=
  bi_grad_phys hQC (fun z z' => hsym z z') x x' e e'

/-- The pair value: the chain-rule summand equals the static pair terms. -/
theorem zsp6_pair_value {μs μ0 : Measure Phase} {Ψ Ψ' : Phase → Phase}
    (hmp : MeasurePreserving Ψ μs μ0) (hinv : ∀ u, Ψ' (Ψ u) = u)
    (Lin RL P0 zPh : Phase → Phase → ℝ)
    (hz : zPh = fun v w => P0 (Ψ v) (Ψ w))
    (hKm : Measurable (fun p : Phase × Phase => RL p.1 p.2))
    (hPm : Measurable (fun p : Phase × Phase => P0 p.1 p.2)) (hΨ' : Measurable Ψ')
    (hsymP0 : ∀ x y, P0 x y = P0 y x)
    (hP0C : ContDiff ℝ 1 (fun p : Phase × Phase => P0 p.1 p.2)) (hΨC : ContDiff ℝ 1 Ψ)
    (hint1 : ∀ x x', Integrable (fun v => P0 (Ψ v) (Ψ x') * Lin v x) μs)
    (hint2 : ∀ x x', Integrable (fun v => P0 (Ψ v) (Ψ x') * RL v x) μs)
    (x x' : Phase) (a a' e e' ef ef' : Pos) :
    ((∫ u, RL (Ψ' u) (Ψ' (Ψ x)) * P0 u (Ψ x') ∂μ0)
      + (∫ u, RL (Ψ' u) (Ψ' (Ψ x')) * P0 u (Ψ x) ∂μ0)
      - (RL (Ψ' (Ψ x)) (Ψ' (Ψ x')) + RL (Ψ' (Ψ x')) (Ψ' (Ψ x))))
    + fderiv ℝ (fun q : Phase × Phase => P0 q.1 q.2) (Ψ x, Ψ x')
        (fderiv ℝ Ψ x (0, a - ef), fderiv ℝ Ψ x' (0, a' - ef'))
    = -(RL x x' + RL x' x)
      + ((∫ w, zPh x w * (RL w x' - Lin w x') ∂μs) + ∫ w, (RL w x - Lin w x) * zPh w x' ∂μs)
      + ((∫ v, Lin v x * zPh v x' ∂μs) + ∫ v, zPh x v * Lin v x' ∂μs)
      + (inner ℝ (beG zPh x x') (a - e) + inner ℝ (beG zPh x' x) (a' - e'))
      + (inner ℝ (beG zPh x x') (e - ef) + inner ℝ (beG zPh x' x) (e' - ef')) := by
  have hp := zsp6_pair_final hmp hinv Lin RL P0 zPh hz hKm hPm hΨ' hsymP0 hP0C hΨC hint1 hint2
    x x' (a - ef) (a' - ef')
  rw [← zsp6_chain hP0C hΨC x x' (0, a - ef) (0, a' - ef')]
  rw [hp]
  have hs1 : inner ℝ (beG zPh x x') (a - ef) = inner ℝ (beG zPh x x') (a - e) +
      inner ℝ (beG zPh x x') (e - ef) := by
    rw [← inner_add_right]; congr 1; abel
  have hs2 : inner ℝ (beG zPh x' x) (a' - ef') = inner ℝ (beG zPh x' x) (a' - e') +
      inner ℝ (beG zPh x' x) (e' - ef') := by
    rw [← inner_add_right]; congr 1; abel
  rw [hs1, hs2]
  ring

end RieszChaos.ProofsB
