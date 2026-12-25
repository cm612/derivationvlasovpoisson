module

public import ChaosF.Level1.Proofs.ShellDerivative
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set
open scoped ENNReal

private theorem signed_restore_majorant_split {D₀ Δ l z ε : ℝ}
    (hΔ : 0 ≤ Δ) (hΔD : Δ ≤ D₀) (hl : 0 ≤ l) (hε : 0 < ε) (hz : ε ≤ z) :
    D₀*min 1 (l/z) ≤ Δ+(D₀-Δ)*(l/ε) := by
  have h : min 1 (l/z) ≤ l/ε :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_left hl hε hz)
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (l/z)) hΔ
  have h₂ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hΔD)
  nlinarith only [h₁,h₂]

/-- Sum the dyadic derivative majorants and spend the mixed price only
on the unchanged part of the displacement. -/
theorem signed_incr_restore_majorant_sum (σ : ℝ) (hσ : 0 < σ ∧ σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι]
      (D : Pos → Pos) (Ds : ι → Pos → Pos) (z : ι → ℝ)
      (B ε l D₀ Δ : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (hl : 0 ≤ l)
      (hΔ : 0 ≤ Δ) (hΔD : Δ ≤ D₀) (hz : ∀ k, ε ≤ z k)
      (hD : ∀ x, fderiv ℝ D x = ∑ k, fderiv ℝ (Ds k) x)
      (hSupp : ∀ k x, 2*z k < ‖x‖ → Ds k x=0)
      (hreg : ∀ k, ContDiffOn ℝ 2 (Ds k) {x | x ≠ 0})
      (hreg₀ : ∀ k, z k ≠ ε → ContDiff ℝ 2 (Ds k))
      (h1 : ∀ k x, x ≠ 0 → ‖fderiv ℝ (Ds k) x‖ ≤
        B*(z k)^(-(3:ℝ))*(1+(if z k=ε then (z k/‖x‖)^σ else 0)))
      (h2 : ∀ k x, x ≠ 0 → ‖iteratedFDeriv ℝ 2 (Ds k) x‖ ≤
        B*(z k)^(-(4:ℝ))*(1+(if z k=ε then (z k/‖x‖)^(σ+1) else 0))),
      ∃ H : Pos → ℝ, Measurable H ∧ (∀ x,0 ≤ H x) ∧
        (∀ x y, ‖x-y‖ ≤ l → D₀*‖fderiv ℝ D x-fderiv ℝ D y‖ ≤
          (Δ+(D₀-Δ)*(l/ε))*(H x+H y)) ∧
        (∫⁻ x, ENNReal.ofReal (H x)) ≤ ENNReal.ofReal (C*B*(Fintype.card ι)) := by
  obtain ⟨C,hC,hShell⟩ := ChaosF.Proofs.shell_derivative_majorant_proof σ hσ
  refine ⟨C,hC,?_⟩
  intro ι _ D Ds z B ε l D₀ Δ hB hε hl hΔ hΔD hz hD hSupp hreg hreg₀ h1 h2
  classical
  choose G hGm hG₀ hG hmass using fun k =>
    hShell B ε (z k) l hB hε (hz k) hl (Ds k) (hSupp k) (hreg k) (hreg₀ k) (h1 k) (h2 k)
  let H := fun x => ∑ k,G k x
  have hD₀ : 0 ≤ D₀ := hΔ.trans hΔD
  refine ⟨H,Finset.measurable_sum _ (fun k _ => hGm k),fun x => Finset.sum_nonneg (fun k _ => hG₀ k x),?_,?_⟩
  · intro x y hxy
    rw [hD x,hD y,←Finset.sum_sub_distrib]
    calc
      _ ≤ D₀*(∑ k,‖fderiv ℝ (Ds k) x-fderiv ℝ (Ds k) y‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hD₀
      _ ≤ D₀*(∑ k,min 1 (l/z k)*(G k x+G k y)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hG k x y hxy) hD₀
      _ = ∑ k, (D₀*min 1 (l/z k))*(G k x+G k y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ ∑ k, (Δ+(D₀-Δ)*(l/ε))*(G k x+G k y) := by
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
          (signed_restore_majorant_split hΔ hΔD hl hε (hz k)) (add_nonneg (hG₀ k x) (hG₀ k y))
      _ = _ := by unfold H; rw [←Finset.mul_sum,Finset.sum_add_distrib]
  · calc
      _ = ∑ k,∫⁻ x,ENNReal.ofReal (G k x) := by
        have he (x : Pos) : ENNReal.ofReal (H x)=∑ k,ENNReal.ofReal (G k x) :=
          ENNReal.ofReal_sum_of_nonneg (fun k _ => hG₀ k x)
        simp_rw [he]
        exact lintegral_finsetSum _ (fun k _ => (hGm k).ennreal_ofReal)
      _ ≤ ∑ _ : ι, ENNReal.ofReal (C*B) := Finset.sum_le_sum fun k _ => hmass k
      _ = _ := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        congr 1
        ring

end ChaosF.S7
