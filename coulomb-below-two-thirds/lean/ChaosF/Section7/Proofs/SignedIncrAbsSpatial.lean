module

public import ChaosF.Section7.Proofs.SignedIncrQuarterDensity
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6
open CoulombCutoff (Pos)
open scoped NNReal

/-- The segment identity and a uniform interpolated inverse Jacobian
give the absolute conditional moment directly from the spatial
(L^1) norm of the derivative. The segment parameter adds no loss. -/
theorem signed_incr_abs_spatial :
    ∃ C : ℝ, 0<C ∧ ∀ (Y Q D : Pos → Pos) (b : Pos → ℝ) (a : Pos) (R B V : ℝ),
    0<R → 0≤B → 0≤V → (∀ x, 0≤b x) → (∀ x, b x≤B) →
    (∀ x, 1<‖x‖ → b x=0) → (∀ x, ‖Q x‖≤V) →
    Integrable (fun z => ‖fderiv ℝ D z‖) volume →
    (∀ θ ∈ Icc (0:ℝ) 1, ∃ φ : Pos → Pos,
      (∀ x, Y x+θ • Q x = a-R • φ x) ∧ dist (φ 0) 0≤1/8 ∧
      ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0) ∧
      (∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ φ x) ∧
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖≤1/4)) →
    (∀ x, D (Y x+Q x)-D (Y x) =
      ∫ θ in Icc (0:ℝ) 1, fderiv ℝ D (Y x+θ • Q x) (Q x)) →
    AEStronglyMeasurable (fun x => b x*‖D (Y x+Q x)-D (Y x)‖) volume →
    Integrable (fun p : Pos×ℝ => b p.1*‖fderiv ℝ D (Y p.1+p.2 • Q p.1)‖)
      (volume.prod (volume.restrict (Icc (0:ℝ) 1))) →
    (∫ x, b x*‖D (Y x+Q x)-D (Y x)‖) ≤
      V*(C*B*R^(-(3:ℝ))*(∫ z, ‖fderiv ℝ D z‖)) := by
  obtain ⟨C,hC,hd⟩ := signed_incr_quarter_absolute_density
  refine ⟨C,hC,?_⟩
  intro Y Q D b a R B V hR hB hV hb hbB hb₀ hQ hD hgeo hseg hMeas hInt
  let I := Icc (0:ℝ) 1
  let H := fun p : Pos×ℝ => b p.1*‖fderiv ℝ D (Y p.1+p.2 • Q p.1)‖
  let F := fun p : Pos×ℝ => ‖fderiv ℝ D (Y p.1+p.2 • Q p.1) (Q p.1)‖
  have hcomp : ∀ᵐ x ∂(volume : Measure Pos), Integrable (fun θ => H (x,θ))
      (volume.restrict I) := hInt.prod_right_ae
  have hH₀ (p : Pos×ℝ) : 0≤H p := mul_nonneg (hb _) (norm_nonneg _)
  have hleft : ∀ᵐ x ∂(volume : Measure Pos),
      b x*‖D (Y x+Q x)-D (Y x)‖ ≤ V*(∫ θ in I, H (x,θ)) := by
    filter_upwards [hcomp] with x hx
    rw [hseg,←integral_const_mul]
    calc
      _ ≤ b x*(∫ θ in I, F (x,θ)) := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hb x)
      _ = ∫ θ in I,b x*F (x,θ) := (integral_const_mul _ _).symm
      _ ≤ ∫ θ in I,V*H (x,θ) := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun θ => mul_nonneg (hb x) (norm_nonneg _))
        · exact hx.const_mul _
        · refine Filter.Eventually.of_forall fun θ => ?_
          have hh := ((fderiv ℝ D (Y x+θ • Q x)).le_opNorm (Q x)).trans
            (mul_le_mul_of_nonneg_left (hQ x) (norm_nonneg _))
          exact (mul_le_mul_of_nonneg_left hh (hb x)).trans_eq (by unfold H; ring)
  have hHi := hInt.integral_prod_left.const_mul V
  have hLi : Integrable (fun x => b x*‖D (Y x+Q x)-D (Y x)‖) volume := by
    apply hHi.mono' hMeas
    filter_upwards [hleft] with x hx
    simpa only [Real.norm_of_nonneg (mul_nonneg (hb x) (norm_nonneg _))] using hx
  refine (integral_mono_ae hLi hHi hleft).trans ?_
  rw [integral_const_mul,integral_integral_swap hInt]
  apply mul_le_mul_of_nonneg_left _ hV
  let K := C*B*R^(-(3:ℝ))*(∫ z, ‖fderiv ℝ D z‖)
  calc
    _ ≤ ∫ _ in I, K := by
      apply integral_mono_ae hInt.integral_prod_right (integrable_const K)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      obtain ⟨φ,heq,hc,ha,hφ,hφn⟩ := hgeo θ hθ
      have hh := hd φ b B hB hc ha hφ hφn hb (fun x _ => hbB x) hb₀
        a R hR (fun z => ‖fderiv ℝ D z‖) (fun _ => norm_nonneg _) hD
      simpa only [H,heq] using hh
    _ = K := by simp [I,Measure.real]

end ChaosF.S7
