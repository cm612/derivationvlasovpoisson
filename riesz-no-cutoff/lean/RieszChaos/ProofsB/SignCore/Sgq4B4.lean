module

public import RieszChaos.ProofsB.SignCore.Sgq4B3

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {M : ℕ} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}
variable {Δ : ι → P → (ι × κ → ℝ) → ℝ}

/-- The product rule for the adjoint, at a point where the data are differentiable. -/
theorem sgq4_adj_expand (A0 : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l0 : (ι × κ → ℝ) → ℝ) (e : ι × κ) (φ : (ι × κ → ℝ) → ℝ) (x : ι × κ → ℝ)
    (hAd : ∀ c, DifferentiableAt ℝ (fun y => (A0 y)⁻¹ c e) x) (hφd : DifferentiableAt ℝ φ x) :
    sgqAdj A0 l0 e φ x =
      -(∑ c, (sgqPd c (fun y => (A0 y)⁻¹ c e) x * φ x + (A0 x)⁻¹ c e * sgqPd c φ x))
        - φ x * ∑ c, (A0 x)⁻¹ c e * sgqPd c l0 x := by
  unfold sgqAdj
  rw [Finset.sum_congr rfl (fun c _ => sgq0_pd_mul c (hAd c) hφd)]

/-- The adjoint in terms of the sum of the coefficients, given by `sgq_coeff`. -/
theorem sgq4_adj_coeff (A0 : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l0 : (ι × κ → ℝ) → ℝ) (e : ι × κ) (φ : (ι × κ → ℝ) → ℝ) (x : ι × κ → ℝ) (s : ℝ)
    (hAd : ∀ c, DifferentiableAt ℝ (fun y => (A0 y)⁻¹ c e) x) (hφd : DifferentiableAt ℝ φ x)
    (H : (∑ c, sgqPd c (fun y => (A0 y)⁻¹ c e) x) + ∑ c, (A0 x)⁻¹ c e * sgqPd c l0 x = s) :
    sgqAdj A0 l0 e φ x = -(∑ c, (A0 x)⁻¹ c e * sgqPd c φ x) - φ x * s := by
  rw [sgq4_adj_expand A0 l0 e φ x hAd hφd]
  have hs1 : ∑ c, (sgqPd c (fun y => (A0 y)⁻¹ c e) x * φ x + (A0 x)⁻¹ c e * sgqPd c φ x) =
      (∑ c, sgqPd c (fun y => (A0 y)⁻¹ c e) x) * φ x + ∑ c, (A0 x)⁻¹ c e * sgqPd c φ x := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  rw [hs1]
  linear_combination (-(φ x)) * H

/-- The derivative of the negative of a function. -/
theorem sgq4_pd_neg (φ : (ι × κ → ℝ) → ℝ) (c : ι × κ) (x : ι × κ → ℝ) :
    sgqPd c (fun y => -φ y) x = -sgqPd c φ x := by
  unfold sgqPd
  rw [show (fun y => -φ y) = -φ from rfl, fderiv_neg]
  rfl

/-- Linearity of the adjoint, at the points where the functions are differentiable. -/
theorem sgq4_adj_add (A0 : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l0 : (ι × κ → ℝ) → ℝ) (e : ι × κ) (φ ψ : (ι × κ → ℝ) → ℝ) (x : ι × κ → ℝ)
    (hAd : ∀ c, DifferentiableAt ℝ (fun y => (A0 y)⁻¹ c e) x)
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    sgqAdj A0 l0 e (fun y => φ y + ψ y) x = sgqAdj A0 l0 e φ x + sgqAdj A0 l0 e ψ x := by
  rw [sgq4_adj_expand A0 l0 e (fun y => φ y + ψ y) x hAd (hφ.add hψ),
    sgq4_adj_expand A0 l0 e φ x hAd hφ,
    sgq4_adj_expand A0 l0 e ψ x hAd hψ]
  have hsum : ∀ c, sgqPd c (fun y => φ y + ψ y) x = sgqPd c φ x + sgqPd c ψ x :=
    fun c => sgq0_pd_add c hφ hψ
  simp only [hsum, mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- Sign of the adjoint. -/
theorem sgq4_adj_neg (A0 : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l0 : (ι × κ → ℝ) → ℝ) (e : ι × κ) (φ : (ι × κ → ℝ) → ℝ) (x : ι × κ → ℝ)
    (hAd : ∀ c, DifferentiableAt ℝ (fun y => (A0 y)⁻¹ c e) x) (hφ : DifferentiableAt ℝ φ x) :
    sgqAdj A0 l0 e (fun y => -φ y) x = -sgqAdj A0 l0 e φ x := by
  rw [sgq4_adj_expand A0 l0 e (fun y => -φ y) x hAd hφ.neg,
    sgq4_adj_expand A0 l0 e φ x hAd hφ]
  simp only [sgq4_pd_neg, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- The adjoint depends only on the values on an open set. -/
theorem sgq4_adj_congr (A0 : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l0 : (ι × κ → ℝ) → ℝ) (e : ι × κ) {V : Set (ι × κ → ℝ)} (hV : IsOpen V)
    {φ ψ : (ι × κ → ℝ) → ℝ} (h : ∀ y ∈ V, φ y = ψ y) {x : ι × κ → ℝ} (hx : x ∈ V) :
    sgqAdj A0 l0 e φ x = sgqAdj A0 l0 e ψ x := by
  unfold sgqAdj
  rw [h x hx]
  have hc : ∀ c, sgqPd c (fun y => (A0 y)⁻¹ c e * φ y) x =
      sgqPd c (fun y => (A0 y)⁻¹ c e * ψ y) x := fun c =>
    sgq0_pd_congr hV (fun y hy => by simp only [h y hy]) hx c
  simp only [hc]

/-- A differentiable inverse entry, from `sgq_inv`. -/
theorem sgq4_inv_diff (w : SgqWeight U W) (d : SgqData M U W β A l) (p : P) {x : ι × κ → ℝ}
    (hx : x ∈ U p) (c e : ι × κ) :
    DifferentiableAt ℝ (fun y => (A p y)⁻¹ c e) x :=
  sgq0_diff (w.isOpen p) ((sgq_inv w d 0 (Nat.zero_le _) c e).1 p) hx

end RieszChaos.ProofsB
