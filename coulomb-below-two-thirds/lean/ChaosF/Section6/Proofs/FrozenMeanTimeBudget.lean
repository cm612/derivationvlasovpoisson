module
public import ChaosF.Section6.Proofs.GuardIntegrals

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs

/-- Integrating the triangular time factor costs a coarse row entry,
with no additional loss from the duration of a short visit. -/
theorem frozen_time_budget {F : Pred} {N : ℕ} (s t : ℝ) (Zh : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ht : t∈Icc s F.θ) (hR : 0<scRf N) (i k : Fin N) :
    charge N * (∫ u in Ioc s t, (t-u)*((scRf N+‖(F.rel s Zh i k u).1‖)^3)⁻¹)  ≤ 
      F.Bw s Zh (Icc F.α F.θ) i k := by
  let W := fun u => ((scRf N+‖(F.rel s Zh i k u).1‖)^3)⁻¹
  have hW : IntegrableOn W (Icc F.α F.θ) volume := guard_B_int s Zh P Bs T pad Cf cf h i k hR
  have hJ : Ioc s t ⊆ Icc F.α F.θ := fun u hu => ⟨h.mem.1.trans hu.1.le,hu.2.trans ht.2⟩
  have hW' : IntegrableOn (fun u => scTau N*W u) (Icc F.α F.θ) volume := hW.const_mul _
  have hI : IntegrableOn (fun u => (t-u)*W u) (Ioc s t) volume := by
    have hc : ContinuousOn W (Icc F.α F.θ) :=
      (((continuousOn_const.add (guard_rel_cont s Zh P Bs T pad Cf cf h i k).fst.norm).pow 3).inv₀
        (fun u _ => pow_ne_zero _ (add_pos_of_pos_of_nonneg hR (norm_nonneg _)).ne'))
    exact (((continuousOn_const.sub continuousOn_id).mul
      (hc.mono (Icc_subset_Icc h.mem.1 ht.2))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hθ : t-s ≤ scTau N := by linarith [h.ok.length,h.mem.1,ht.2]
  have hτ : 0 ≤ scTau N := (sub_nonneg.mpr ht.1).trans hθ
  have hq : 0 ≤ charge N := by unfold charge; positivity
  change charge N*(∫ u in Ioc s t, (t-u)*W u)  ≤ 
    charge N*scTau N*(∫ u in Icc F.α F.θ, W u)
  calc
    _ ≤ charge N*(∫ u in Ioc s t, scTau N*W u) := by
      apply mul_le_mul_of_nonneg_left _ hq
      apply setIntegral_mono_on hI (hW'.mono_set hJ) measurableSet_Ioc
      intro u hu
      exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) (by unfold W; positivity)
    _ ≤ charge N*(∫ u in Icc F.α F.θ, scTau N*W u) := by
      apply mul_le_mul_of_nonneg_left _ hq
      exact setIntegral_mono_set hW' (ae_of_all _ fun u => by unfold W; positivity)
        (ae_of_all _ fun _ hu => hJ hu)
    _ = _ := by rw [integral_const_mul,mul_assoc]

end ChaosF.S6
