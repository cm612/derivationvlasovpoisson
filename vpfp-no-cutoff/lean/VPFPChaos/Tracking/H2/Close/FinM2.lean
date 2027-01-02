module

public import VPFPChaos.Tracking.H2.Close.FinM
public import VPFPChaos.Tracking.H2.Close.FinG1

/-!
# H2 closing, FinM2: joint measurability of the flux and source pieces
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

lemma trkH2f_coord_vec_meas {n : ℕ} (j : Fin n) :
    Measurable (fun x : ℝ × (Fin n → Phase) => x.2 j) :=
  (measurable_pi_apply j).comp measurable_snd

lemma trkH2f_c_meas {φ : Pos → ℝ} {N n : ℕ} {E : ℝ → Pos → Pos} {t T : ℝ}
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (i : Fin n) :
    Measurable (fun x : ℝ × (Fin n → Phase) =>
      trkH2_c φ (trkH2_a N) N E (fun _ => x.2) (trkH2f_cl t x.1) i) := by
  have hcont := trkH2c_continuous_c (φ := φ) hφ hN (T := T) (E := E) hE i
  have hcomp : Continuous fun x : ℝ × (Fin n → Phase) =>
      trkH2_c φ (trkH2_a N) N (trkH2c_Eclamp T E) (fun _ => x.2) (trkH2f_cl t x.1) i :=
    hcont.comp (((trkH2f_cl_cont t).comp continuous_fst).prodMk continuous_snd)
  have heq : (fun x : ℝ × (Fin n → Phase) =>
      trkH2_c φ (trkH2_a N) N E (fun _ => x.2) (trkH2f_cl t x.1) i)
      = fun x : ℝ × (Fin n → Phase) =>
      trkH2_c φ (trkH2_a N) N (trkH2c_Eclamp T E) (fun _ => x.2) (trkH2f_cl t x.1) i := by
    funext x
    have hs : trkH2f_cl t x.1 ∈ Icc (0 : ℝ) T :=
      ⟨(trkH2f_cl_mem ht0 x.1).1, (trkH2f_cl_mem ht0 x.1).2.trans htT⟩
    exact trkH2f_c_clamp hs (fun _ => x.2) i
  rw [heq]
  exact hcomp.measurable

/-- The flux density is measurable in `(time, configuration)`. -/
lemma trkH2f_H2_meas {φ : Pos → ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos} {t T : ℝ} (hk : k ≤ n)
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) (ht0 : 0 ≤ t) (htT : t ≤ T)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Measurable (fun x : ℝ × (Fin n → Phase) =>
      trkH2_fluxAt φ (trkH2_a N) N E hk (trkH2f_cl t x.1) ψ x.2) := by
  have hdiff : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hD : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
  have hrew : (fun x : ℝ × (Fin n → Phase) =>
      trkH2_fluxAt φ (trkH2_a N) N E hk (trkH2f_cl t x.1) ψ x.2)
      = fun x : ℝ × (Fin n → Phase) => ∑ i : Fin k,
        fderiv ℝ ψ (trkH2_sub hk x.2)
          (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos
            (trkH2_c φ (trkH2_a N) N E (fun _ => x.2) (trkH2f_cl t x.1) (Fin.castLE hk i)
              + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
                  trkH2_A φ (trkH2_a N) ((x.2 (Fin.castLE hk i)).1 - (x.2 j).1) else 0))) := by
    funext x
    unfold trkH2_fluxAt
    refine Finset.sum_congr rfl fun i _ => ?_
    exact inner_gradV hdiff (trkH2_sub hk x.2) i _
  rw [hrew]
  refine Finset.measurable_sum _ fun i _ => ?_
  have hsum : Measurable (fun x : ℝ × (Fin n → Phase) =>
      ∑ j : Fin n, if k ≤ (j : ℕ) then
        trkH2_A φ (trkH2_a N) ((x.2 (Fin.castLE hk i)).1 - (x.2 j).1) else 0) :=
    Finset.measurable_sum _ fun j _ =>
      trkH2f_ite_meas _ ((trkH2f_A_meas hφ hN).comp
        ((trkH2f_coord_meas (Fin.castLE hk i)).sub (trkH2f_coord_meas j)))
  have hβ : Measurable (fun x : ℝ × (Fin n → Phase) =>
      trkH2_c φ (trkH2_a N) N E (fun _ => x.2) (trkH2f_cl t x.1) (Fin.castLE hk i)
        + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
            trkH2_A φ (trkH2_a N) ((x.2 (Fin.castLE hk i)).1 - (x.2 j).1) else 0) :=
    (trkH2f_c_meas hφ hN hE ht0 htT (Fin.castLE hk i)).add ((measurable_const_smul _).comp hsum)
  have hΦ : Continuous fun p : ((Fin k → Phase) →L[ℝ] ℝ) × Pos =>
      p.1 (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos p.2)) :=
    continuous_fst.clm_apply ((slotCLM i).continuous.comp
      ((ContinuousLinearMap.inr ℝ Pos Pos).continuous.comp continuous_snd))
  have hL : Measurable (fun x : ℝ × (Fin n → Phase) => fderiv ℝ ψ (trkH2_sub hk x.2)) :=
    hD.measurable.comp (trkH2f_sub_meas hk)
  exact Measurable.comp (g := fun p : ((Fin k → Phase) →L[ℝ] ℝ) × Pos =>
      p.1 (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos p.2)))
    (f := fun x : ℝ × (Fin n → Phase) => (fderiv ℝ ψ (trkH2_sub hk x.2),
      trkH2_c φ (trkH2_a N) N E (fun _ => x.2) (trkH2f_cl t x.1) (Fin.castLE hk i)
        + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
            trkH2_A φ (trkH2_a N) ((x.2 (Fin.castLE hk i)).1 - (x.2 j).1) else 0))
    hΦ.measurable (hL.prodMk hβ)

/-- The scalar source is measurable in `(time, configuration)`. -/
lemma trkH2f_source_meas {φ : Pos → ℝ} {N n k : ℕ} {ν t T α : ℝ} {E : ℝ → Pos → Pos}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hk : k ≤ n)
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) (ht : 0 < t) (htT : t ≤ T)
    (hB : trkH2_Backward ν t E u Gfun) :
    Measurable (fun x : ℝ × (Fin n → Phase) =>
      trkH2_sourceAt φ N ν E k hk α Gfun (trkH2f_cl t x.1) x.2) := by
  have hG : ∀ j : Fin n, Measurable (fun x : ℝ × (Fin n → Phase) =>
      Gfun (trkH2f_cl t x.1) (x.2 j)) := fun j =>
    (trkH2f_Gfun_cont ht hB).measurable.comp (measurable_fst.prodMk (trkH2f_coord_vec_meas j))
  have hS1 : Measurable (fun x : ℝ × (Fin n → Phase) => ∑ i : Fin k,
      inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => x.2) (trkH2f_cl t x.1) (Fin.castLE hk i))
        (Gfun (trkH2f_cl t x.1) (x.2 (Fin.castLE hk i)))) :=
    Finset.measurable_sum _ fun i _ =>
      continuous_inner.measurable.comp ((trkH2f_c_meas hφ hN hE ht.le htT (Fin.castLE hk i)).prodMk
        (hG (Fin.castLE hk i)))
  have hS2 : Measurable (fun x : ℝ × (Fin n → Phase) => ∑ j : Fin n,
      if k ≤ (j : ℕ) then ∑ i : Fin n, if i ≠ j then
        inner ℝ (trkH2_A φ (trkH2_a N) ((x.2 j).1 - (x.2 i).1)) (Gfun (trkH2f_cl t x.1) (x.2 j))
        else 0 else 0) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    refine trkH2f_ite_meas _ ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    refine trkH2f_ite_meas _ ?_
    exact continuous_inner.measurable.comp (((trkH2f_A_meas hφ hN).comp
      ((trkH2f_coord_meas j).sub (trkH2f_coord_meas i))).prodMk (hG j))
  have hS3 : Measurable (fun x : ℝ × (Fin n → Phase) => ∑ j : Fin n,
      if k ≤ (j : ℕ) then ‖Gfun (trkH2f_cl t x.1) (x.2 j)‖ ^ 2 else 0) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact trkH2f_ite_meas _ ((hG j).norm.pow_const 2)
  unfold trkH2_sourceAt
  exact ((measurable_const.mul hS1).add (measurable_const.mul hS2)).add
    (measurable_const.mul hS3)

end VPFPChaos.Tracking.H2.Close
