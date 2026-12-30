module

public import RieszChaos.ProofsB.Lead.HsjB3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.SoftGrad

namespace RieszChaos.ProofsB.HsjB

lemma hsj_pointwise (a b : ℝ → ℝ) (t u : ℝ) :
    (∫ r in (0:ℝ)..t, a r) * (∫ r in (0:ℝ)..u, b r)
      = ∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u, a r * b r' := by
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr (fun r _ => (intervalIntegral.integral_const_mul _ _).symm)

lemma hsj_clamp_id {T : ℝ} {r : ℝ} (hr : r ∈ Icc (0:ℝ) T) : max 0 (min r T) = r := by
  rw [min_eq_left hr.2, max_eq_right hr.1]

set_option maxHeartbeats 800000 in
lemma hsj_lhs_eq {T0 T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (hTT0 : T ≤ T0)
    {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (huT : u ≤ T) :
    ∫ p : Phase × Phase, (∫ r in (0:ℝ)..t, bSourceKernel χ d f Φ r p.1 p.2)
        * (∫ r in (0:ℝ)..u, bSourceKernel χ d f Φ r p.1 p.2) ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      = ∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u, ∫ p : Phase × Phase,
          bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have hfin := hsj_B_finite hb
  have hu : 0 ≤ u := ht.trans htu
  obtain ⟨M, hM0, hM⟩ := hsj_Bt_bound hb hΦ hT0 hχ hd hd1 hTT0
  have hG := hsj_Bt_cont hb hΦ hT0 hχ hd hTT0
  have hGc : Continuous (fun q : ℝ × ℝ × (Phase × Phase) =>
      bSourceKernel χ d f Φ (max 0 (min q.1 T)) q.2.2.1 q.2.2.2
        * bSourceKernel χ d f Φ (max 0 (min q.2.1 T)) q.2.2.1 q.2.2.2) := by
    have h1 := hG.comp (by fun_prop : Continuous (fun q : ℝ × ℝ × (Phase × Phase) => (q.1, q.2.2)))
    have h2 := hG.comp (by fun_prop : Continuous (fun q : ℝ × ℝ × (Phase × Phase) => (q.2.1, q.2.2)))
    exact h1.mul h2
  have hMM : ∀ (r r' : ℝ) (p : Phase × Phase), |bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2
      * bSourceKernel χ d f Φ (max 0 (min r' T)) p.1 p.2| ≤ M * M := fun r r' p => by
    rw [abs_mul]
    exact mul_le_mul (hM r p) (hM r' p) (abs_nonneg _) hM0
  have hfub := hsj_fub ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) t u ht hu
    (fun (r r' : ℝ) (p : Phase × Phase) => bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2
      * bSourceKernel χ d f Φ (max 0 (min r' T)) p.1 p.2) hGc (M * M) hMM
  have hsubt : ∀ r ∈ uIcc (0:ℝ) t, r ∈ Icc (0:ℝ) T := fun r hr => by
    rw [uIcc_of_le ht] at hr
    exact ⟨hr.1, hr.2.trans (htu.trans huT)⟩
  have hsubu : ∀ r ∈ uIcc (0:ℝ) u, r ∈ Icc (0:ℝ) T := fun r hr => by
    rw [uIcc_of_le hu] at hr
    exact ⟨hr.1, hr.2.trans huT⟩
  have hstep1 : ∫ p : Phase × Phase, (∫ r in (0:ℝ)..t, bSourceKernel χ d f Φ r p.1 p.2)
        * (∫ r in (0:ℝ)..u, bSourceKernel χ d f Φ r p.1 p.2) ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      = ∫ p : Phase × Phase, (∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u,
          bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2
            * bSourceKernel χ d f Φ (max 0 (min r' T)) p.1 p.2)
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    congr 1
    funext p
    have hc1 : (∫ r in (0:ℝ)..t, bSourceKernel χ d f Φ r p.1 p.2)
        = ∫ r in (0:ℝ)..t, bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2 :=
      intervalIntegral.integral_congr (fun r hr => by
        show bSourceKernel χ d f Φ r p.1 p.2 = bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2
        rw [hsj_clamp_id (hsubt r hr)])
    have hc2 : (∫ r in (0:ℝ)..u, bSourceKernel χ d f Φ r p.1 p.2)
        = ∫ r in (0:ℝ)..u, bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2 :=
      intervalIntegral.integral_congr (fun r hr => by
        show bSourceKernel χ d f Φ r p.1 p.2 = bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2
        rw [hsj_clamp_id (hsubu r hr)])
    rw [hc1, hc2]
    exact hsj_pointwise (fun r => bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2)
      (fun r => bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2) t u
  have hstep3 : (∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u, ∫ p : Phase × Phase,
          bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2
            * bSourceKernel χ d f Φ (max 0 (min r' T)) p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      = ∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u, ∫ p : Phase × Phase,
          bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    intervalIntegral.integral_congr (fun r hr =>
      intervalIntegral.integral_congr (fun r' hr' => by
        congr 1
        funext p
        show bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2
            * bSourceKernel χ d f Φ (max 0 (min r' T)) p.1 p.2
          = bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2
        rw [hsj_clamp_id (hsubt r hr), hsj_clamp_id (hsubu r' hr')]))
  rw [hstep1, hfub, hstep3]

end RieszChaos.ProofsB.HsjB
