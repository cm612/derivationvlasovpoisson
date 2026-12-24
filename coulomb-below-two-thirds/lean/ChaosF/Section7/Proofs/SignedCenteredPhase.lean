module

public import ChaosF.Section7.Proofs.SignedCenteredVariance
public import ChaosF.Setting.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace ChaosF.S7
open MeasureTheory

/-- Orthogonality of independent centred sources in each component of
the forward impulse. The product phase norm is the maximum of the two
Euclidean norms, giving at most a factor two. -/
theorem signed_centered_phase_square {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (X : ι → α → Phase) (hX : ∀ i, MemLp (X i) 2 μ) :
    ∫ Z : ι → α, ‖∑ i, (X i (Z i)-∫ z, X i z ∂μ)‖^2
      ∂(Measure.pi fun _ : ι => μ) ≤
      2*∑ i, ∫ z, ‖X i z‖^2 ∂μ := by
  classical
  let ν := Measure.pi fun _ : ι => μ
  let c := fun i => ∫ z, X i z ∂μ
  let Y := fun Z : ι → α => ∑ i, (X i (Z i)-c i)
  let p : Bool → Phase →L[ℝ] Pos := fun k =>
    if k then ContinuousLinearMap.fst ℝ Pos Pos else ContinuousLinearMap.snd ℝ Pos Pos
  let e : Bool → Fin 3 → Phase →L[ℝ] ℝ := fun k j => (EuclideanSpace.proj j).comp (p k)
  have hcomp (k) (j) (i) : MemLp (fun z => e k j (X i z)) 2 μ := (hX i).continuousLinearMap_comp (e k j)
  have hi (i) : Integrable (X i) μ := (hX i).integrable (by norm_num)
  have hcent (k) (j) (i) : ∫ z, e k j (X i z) ∂μ = e k j (c i) :=
    (e k j).integral_comp_comm (hi i)
  have hdec (k) (z : Phase) : ‖p k z‖^2 = ∑ j, (e k j z)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e,Real.norm_eq_abs,sq_abs]
  have hn (z : Phase) : ‖z‖^2 ≤ ‖p true z‖^2+‖p false z‖^2 := by
    change (max ‖z.1‖ ‖z.2‖)^2 ≤ ‖z.1‖^2+‖z.2‖^2
    rw [max_def]
    split_ifs <;> linarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]
  have hcent2 (k) : (∫ Z, ‖p k (Y Z)‖^2 ∂ν) ≤ ∑ i, ∫ z, ‖p k (X i z)‖^2 ∂μ := by
    let S := fun j (Z : ι → α) => ∑ i, (e k j (X i (Z i))-e k j (c i))
    have hS (j : Fin 3) : MemLp (S j) 2 ν := by
      exact memLp_finsetSum _ fun i _ =>
        ((hcomp k j i).comp_measurePreserving (measurePreserving_eval _ i)).sub (memLp_const _)
    have hXj (i : ι) (j : Fin 3) : Integrable (fun z => (e k j (X i z))^2) μ :=
      (hcomp k j i).integrable_sq
    have hL (j : Fin 3) : ∫ Z, (S j Z)^2 ∂ν ≤ ∑ i, ∫ z, (e k j (X i z))^2 ∂μ := by
      have hh := signed_centered_variance_pi μ (fun i z => e k j (X i z)) (hcomp k j)
      simp_rw [hcent] at hh
      exact hh
    calc
      _ = ∑ j : Fin 3, ∫ Z, (S j Z)^2 ∂ν := by
        simp_rw [hdec,show ∀ j Z, e k j (Y Z) = S j Z from fun j Z => by simp [Y,S,map_sum]]
        exact integral_finsetSum _ (fun j _ => (hS j).integrable_sq)
      _ ≤ ∑ j : Fin 3, ∑ i, ∫ z, (e k j (X i z))^2 ∂μ := Finset.sum_le_sum fun j _ => hL j
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        simp_rw [hdec]
        exact (integral_finsetSum _ fun j _ => hXj i j).symm
  have hMem : MemLp Y 2 ν :=
    memLp_finsetSum _ fun i _ => ((hX i).comp_measurePreserving (measurePreserving_eval _ i)).sub (memLp_const _)
  have hInt (k) : Integrable (fun Z => ‖p k (Y Z)‖^2) ν :=
    (hMem.continuousLinearMap_comp (p k)).norm.integrable_sq
  change (∫ Z, ‖Y Z‖^2 ∂ν) ≤ _
  refine (integral_mono hMem.norm.integrable_sq ((hInt true).add (hInt false)) (fun _ => hn _)).trans ?_
  have he' := integral_add (f := fun Z => ‖p true (Y Z)‖^2)
    (g := fun Z => ‖p false (Y Z)‖^2) (hInt true) (hInt false)
  change (∫ Z, ‖p true (Y Z)‖^2+‖p false (Y Z)‖^2 ∂ν) ≤ _
  rw [he']
  refine (add_le_add (hcent2 true) (hcent2 false)).trans ?_
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hb (k) : ∫ z, ‖p k (X i z)‖^2 ∂μ ≤ ∫ z, ‖X i z‖^2 ∂μ := by
    apply integral_mono ((hX i).continuousLinearMap_comp (p k)).norm.integrable_sq
      (hX i).norm.integrable_sq
    intro z
    apply pow_le_pow_left₀ (norm_nonneg _)
    cases k
    · exact norm_snd_le _
    · exact norm_fst_le _
  linarith [hb true,hb false]

end ChaosF.S7
