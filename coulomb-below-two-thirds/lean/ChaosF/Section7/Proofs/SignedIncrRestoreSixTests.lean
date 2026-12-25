module

public import ChaosF.Section7.Proofs.SignedIncrRestoreTimeEnvelope
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal

noncomputable def restoreSixTests (C M W : ℝ≥0∞) (H₁ H₂ H₃ : Pos → ℝ) :
    Fin 6 → Pos → ℝ≥0∞ :=
  ![fun z => C*(M*ENNReal.ofReal (H₁ z)),fun z => C*(M*ENNReal.ofReal (H₁ z)),
    fun z => C*ENNReal.ofReal (H₂ z),fun z => C*ENNReal.ofReal (H₂ z),
    fun z => C*(W*ENNReal.ofReal (H₃ z)),fun z => C*(W*ENNReal.ofReal (H₃ z))]

noncomputable def restoreSixArgs (x y q r : Pos) (u : ℝ) : Fin 6 → Pos :=
  ![x+q,x,x+q,x+r,x+u • r,y+u • r]

theorem restore_six_measurable (C M W : ℝ≥0∞) (H₁ H₂ H₃ : Pos → ℝ)
    (hm₁ : Measurable H₁) (hm₂ : Measurable H₂) (hm₃ : Measurable H₃) (k : Fin 6) :
    Measurable (restoreSixTests C M W H₁ H₂ H₃ k) := by
  have h1 : Measurable (fun z => C*(M*ENNReal.ofReal (H₁ z))) :=
    (hm₁.ennreal_ofReal.const_mul M).const_mul C
  have h2 : Measurable (fun z => C*ENNReal.ofReal (H₂ z)) :=
    hm₂.ennreal_ofReal.const_mul C
  have h3 : Measurable (fun z => C*(W*ENNReal.ofReal (H₃ z))) :=
    (hm₃.ennreal_ofReal.const_mul W).const_mul C
  fin_cases k <;> first | exact h1 | exact h2 | exact h3

theorem restore_six_parameter (C M W : ℝ≥0∞) (H₁ H₂ H₃ : Pos → ℝ)
    (hm₃ : Measurable H₃) (x y q r : Pos) :
    (∫⁻ u in Icc (0:ℝ) 1, ∑ k, restoreSixTests C M W H₁ H₂ H₃ k (restoreSixArgs x y q r u k)) =
      C*(M*(ENNReal.ofReal (H₁ (x+q))+ENNReal.ofReal (H₁ x))+
        (ENNReal.ofReal (H₂ (x+q))+ENNReal.ofReal (H₂ (x+r)))+
        W*(∫⁻ u in Icc (0:ℝ) 1, ENNReal.ofReal (H₃ (x+u • r))+ENNReal.ofReal (H₃ (y+u • r)))) := by
  let I := Icc (0:ℝ) 1
  let h (u : ℝ) := ENNReal.ofReal (H₃ (x+u • r))+ENNReal.ofReal (H₃ (y+u • r))
  let K := M*(ENNReal.ofReal (H₁ (x+q))+ENNReal.ofReal (H₁ x))+
    (ENNReal.ofReal (H₂ (x+q))+ENNReal.ofReal (H₂ (x+r)))
  have hhm : Measurable h := by
    exact ((hm₃.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable).ennreal_ofReal).add
      ((hm₃.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable).ennreal_ofReal)
  have he (u : ℝ) : (∑ k, restoreSixTests C M W H₁ H₂ H₃ k (restoreSixArgs x y q r u k)) =
      C*(K+W*h u) := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,
      restoreSixTests,restoreSixArgs,Matrix.cons_val_zero,Matrix.cons_val_succ,K,h]
    ring
  simp_rw [he]
  have hKh : Measurable (fun u => K+W*h u) := measurable_const.add (hhm.const_mul W)
  rw [lintegral_const_mul C hKh]
  rw [lintegral_add_left (f := fun _ : ℝ => K) measurable_const,lintegral_const_mul _ hhm,lintegral_const]
  have hν : (volume : Measure ℝ).restrict I univ = 1 := by simp [I,Real.volume_Icc]
  change C*(K*((volume : Measure ℝ).restrict I) univ+_) = _
  rw [hν,mul_one]

theorem restore_six_mass (C M W A : ℝ≥0∞) (H₁ H₂ H₃ : Pos → ℝ)
    (hm₁ : Measurable H₁) (hm₂ : Measurable H₂) (hm₃ : Measurable H₃)
    (P₁ P₂ P₃ : ℝ≥0∞)
    (h₁ : (∫⁻ z, ENNReal.ofReal (H₁ z)) ≤ P₁)
    (h₂ : (∫⁻ z, ENNReal.ofReal (H₂ z)) ≤ P₂)
    (h₃ : (∫⁻ z, ENNReal.ofReal (H₃ z)) ≤ P₃) :
    (∑ k, A*(∫⁻ y,restoreSixTests C M W H₁ H₂ H₃ k y)) ≤
      A*C*(2*(M*P₁+P₂+W*P₃)) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,
    restoreSixTests,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  simp only [lintegral_const_mul _ (hm₁.ennreal_ofReal.const_mul _),
    lintegral_const_mul _ (hm₂.ennreal_ofReal),
    lintegral_const_mul _ (hm₃.ennreal_ofReal.const_mul _),
    lintegral_const_mul _ (hm₁.ennreal_ofReal),lintegral_const_mul _ (hm₃.ennreal_ofReal)]
  have he : A*C*(2*(M*P₁+P₂+W*P₃)) =
      A*(C*(M*P₁))+(A*(C*(M*P₁))+(A*(C*P₂)+(A*(C*P₂)+(A*(C*(W*P₃))+ A*(C*(W*P₃)))))) := by ring
  rw [he]
  gcongr

end ChaosF.S7
