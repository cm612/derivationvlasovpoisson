module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section9.Proofs.OmiProjection
public import ChaosF.Section9.Proofs.OmiMixedInt
public import RepulsiveChaos.Likelihood.TransportProof
public import ChaosF.Gen.EnvVel

/-! # Pair scores along the physical path and the far-distance cap -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set

lemma omi_inner_pair {N : ℕ} (hN : 2 ≤ N) {pad Cf cf : ℝ} (E : Env)
    (hE : E.Good pad Cf cf) {t : ℝ} (ht : t ∈ Icc 0 E.T) (z w : Phase)
    {d : ℝ} (hd : 0 < d) (hr : d ≤ ‖z.1 - w.1‖) :
    |pairS E.s (E.K N) t z w| ≤ 2 * Cf * (d ^ 2)⁻¹ := by
  have hpad : t ∈ paddedWindow E.T pad := by
    change -pad < t ∧ t < E.T + pad
    constructor <;> linarith [hE.data.pad_pos,ht.1,ht.2]
  have hs (x : Phase) : ‖E.s t x‖ ≤ Cf :=
    hE.vel.norm_le hpad x
  have he : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hk := (xt_coreForce_norm hE.cut he (z.1 - w.1)).trans
    (inv_anti₀ (by positivity : 0 < d ^ 2) (by gcongr))
  have ha : ‖E.s t z - E.s t w‖ ≤ 2 * Cf :=
    (norm_sub_le _ _).trans (by linarith [hs z,hs w])
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ha hk (norm_nonneg _) (by linarith [hE.data.C_pos]))

lemma omi_inner_cont {N : ℕ} (hN : 2 ≤ N) {pad Cf cf : ℝ} (E : Env)
    (hE : E.Good pad Cf cf) (Z : ℝ → Config N) (hz : E.Solution Z)
    (i j : Fin N) (hij : i ≠ j) :
    ContinuousOn (fun t => pairS E.s (E.K N) t (Z t i) (Z t j)) (Icc 0 E.T) := by
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hz.2 t).continuousAt
  have hp (k : Fin N) : Continuous (fun t => Z t k) := (continuous_apply k).comp hZ
  have hs (k : Fin N) : ContinuousOn (fun t => E.s t (Z t k)) (Icc 0 E.T) := by
    refine (hE.vel.cont).comp
      (continuous_id.prodMk (hp k)).continuousOn ?_
    intro t ht
    refine ⟨?_,mem_univ _⟩
    change -pad < t ∧ t < E.T + pad
    constructor <;> linarith [hE.data.pad_pos,ht.1,ht.2]
  have he : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hk : Continuous (fun t => E.K N ((Z t i).1 - (Z t j).1)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    let X := fun v => (Z v i).1 - (Z v j).1
    have hX : Continuous X := (hp i).fst.sub (hp j).fst
    have hne : X t ≠ 0 := sub_ne_zero.mpr (hz.1 t i j hij)
    exact (coreForce_contAt hE.cut.smooth.continuousOn he hne).comp hX.continuousAt
  exact ContinuousOn.inner ((hs i).sub (hs j)) hk.continuousOn

end ChaosF.Proofs
