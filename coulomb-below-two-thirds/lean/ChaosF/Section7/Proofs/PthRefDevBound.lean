module

public import ChaosF.Section7.Proofs.PthRefVelocity
public import ChaosF.Section7.Proofs.PthCoefDev
public import ChaosF.Section7.Proofs.ErrLeDvv
public import ChaosF.Section4.Proofs.PointwiseSumAssembly

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7 Classical

/-- Use the supremum over both references as the deviation weight on the frozen list. -/
theorem pth_ref_dev_bound {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (pad Cf cf : ℝ) (hE : F.E.Good pad Cf cf) (hsol : F.E.Solution Z) (ht : L.I.InTime F.E.T)
    (hh : 0 < L.I.h) (h₁ : L.I.h ≤ 1) (hN : 2 ≤ N) (hd : L.I.d ≤ dPlus L.I.h N)
    {χ : ℝ → ℝ} {c₀ Λ : ℝ} {m₁ : ℕ} {S₀ : Finset (Fin N)}
    (hl : StepList L.I F.E χ Z c₀ Λ m₁ S₀) (hΛ : 0 ≤ Λ)
    (b : Bool) (D : ℝ) (hD : 4 * Λ ≤ D) (hD' : (1 + Real.exp (max 1 Cf)) * Λ ≤ D) :
    DevBound F L b (Z (L.I.from' b)) D S₀ (fun r => if r ∈ S₀ then dvv F L Z r else 0) := by
  have ha : L.I.a ∈ Icc L.I.a L.I.b := ⟨le_rfl, ht.order⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    split_ifs
    · exact (norm_nonneg _).trans
        (step_dvv_ge F L Z pad Cf cf hE hsol ht.start ht.order ht.stop i b L.I.a ha)
    · exact le_rfl
  · calc
      _ = ∑ i ∈ S₀, dvv F L Z i ^ 2 :=
        Finset.sum_congr rfl fun i hi => by simp only [ite_eq_left hi]
      _ ≤ 4 * Λ * L.I.h := pth_coef_dev F L Z ht.order (Finset.Subset.refl S₀) hl
      _ ≤ D * L.I.h := mul_le_mul_of_nonneg_right hD hh.le
  · intro i hi
    rw [ite_eq_left hi]
    let z := Z (L.I.from' b)
    let H := L.I.h * (L.I.h + a0 L.I.d N) + ∑ l ∈ S₀.erase i, bn F L b z S₀ i l
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
    have hpb (l : Fin N) : 0 ≤ L.I.pb F.E b (z i) (z l) :=
      (pointwise_price_positive L.I F.E ht hh hε hN b (z i) (z l)).2.2
    have hbn (l : Fin N) : 0 ≤ bn F L b z S₀ i l := by
      unfold bn
      split_ifs
      · exact hpb l
      · exact le_rfl
    have hrow :
        (∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E b (z i) (z l) ≤ L.I.d),
          L.I.pb F.E b (z i) (z l)) ≤ ∑ l ∈ S₀.erase i, bn F L b z S₀ i l := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro l hli
      split_ifs with hpr
      · have hNe : Ne F L b z S₀ i l :=
          ⟨hi, Finset.mem_of_mem_erase hli, (Finset.ne_of_mem_erase hli).symm, hpr.trans hd⟩
        rw [bn, ite_eq_left hNe]
      · exact hbn l
    have hH : 0 ≤ H := by
      have ha₀ : 0 ≤ a0 L.I.d N := by unfold a0 scD likelihoodScale charge; positivity
      exact add_nonneg (mul_nonneg hh.le (add_nonneg hh.le ha₀)) (Finset.sum_nonneg fun l _ => hbn l)
    have hV (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
        ‖(Z u i).2 - (L.I.ref F.E Z b u i).2‖ ≤ Λ * H :=
      (norm_snd_le (L.I.dev F.E Z b u i)).trans
        ((hl.pointwise b i hi u hu).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrow) hΛ))
    calc
      _ ≤ (1 + Real.exp (max 1 Cf)) * (Λ * H) :=
        pth_ref_velocity F L Z pad Cf cf hE hsol ht hh h₁ b i _ hV
      _ = ((1 + Real.exp (max 1 Cf)) * Λ) * H := by rw [mul_assoc]
      _ ≤ D * H := mul_le_mul_of_nonneg_right hD' hH

end ChaosF.Proofs
