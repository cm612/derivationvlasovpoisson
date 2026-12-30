module

public import RieszChaos.ProofsB.VarSup.ProcessFieldPath
public import RieszChaos.ProofsB.VarSup.ProcessFieldAlgebra

@[expose] public section

namespace RieszChaos.ProofsB

open Set

/-- After separating the ordered pair sum, the remaining field derivative
is uniformly bounded by a constant times the inverse square root of the sample size. -/
theorem varSup_field_single {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    {P : VarSupExperiment hf} {φ : ProcessTest f T} {ψ : AdjointRepresentative P.D φ}
    (A : VarSupAdjointCurve P ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ s ∈ Ioo (0 : ℝ) T, ∀ z : Config n,
      ∀ t : processTimeInterval T,
        |(varSupFieldSweep A n).G t s z| ≤
          |(n : ℝ)^(-(3/2 : ℝ)) * pairSumFin (varSupFieldH A s t) (P.S n s z)| +
            (n : ℝ)^(-(1/2 : ℝ)) * C := by
  obtain ⟨B, hB, hfield⟩ := hf.field_boundedLipschitz.bounded
  let C := A.B + A.B * B
  refine ⟨C, add_nonneg A.nonneg (mul_nonneg A.nonneg hB), ?_⟩
  intro n hn s hs z t
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1.le, by linarith [hs.2]⟩
  let Z := P.S n s z
  let F (x : Phase) := A.c t s x - A.g t s x (rieszField α f s (position x))
  have hF (x : Phase) : |F x| ≤ C := by
    have hg : |A.g t s x (rieszField α f s (position x))| ≤ A.B * B := by
      rw [← Real.norm_eq_abs]
      exact ((A.g t s x).le_opNorm _).trans
        (mul_le_mul (A.bound s hs t t.2 x).1 (hfield s hsP x) (norm_nonneg _) A.nonneg)
    exact (abs_sub _ _).trans (add_le_add (A.bound s hs t t.2 x).2 hg)
  have hsum : |∑ i, F (Z i)| ≤ (n : ℝ) * C := calc
    _ ≤ ∑ i, |F (Z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, C := Finset.sum_le_sum fun i _ => hF (Z i)
    _ = (n : ℝ) * C := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : (n : ℝ)^(-(3/2 : ℝ)) * (n : ℝ) = (n : ℝ)^(-(1/2 : ℝ)) := by
    simpa only [show -(3/2 : ℝ) + 1 = -(1/2 : ℝ) by norm_num, Real.rpow_one] using
      (Real.rpow_add hnR (-(3/2 : ℝ)) 1).symm
  have heq : (varSupFieldSweep A n).G t s z =
      (n : ℝ)^(-(3/2 : ℝ)) * pairSumFin (varSupFieldH A s t) Z +
        (n : ℝ)^(-(3/2 : ℝ)) * ∑ i, F (Z i) :=
    varSup_field_algebra α f s (A.g t s) (A.c t s) hn Z
  have hdiag : |(n : ℝ)^(-(3/2 : ℝ)) * ∑ i, F (Z i)| ≤ (n : ℝ)^(-(1/2 : ℝ)) * C := by
    have hp := Real.rpow_nonneg hnR.le (-(3/2 : ℝ))
    rw [abs_mul, abs_of_nonneg hp, ← hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum hp
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hdiag)

end RieszChaos.ProofsB
