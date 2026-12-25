module

public import ChaosF.Final.Proofs.TrjTop
public import ChaosF.Final.Proofs.FluxDefs

/-! # Part F, flux correction, `flx_Int` (prefix `fli_`, file FluxIntgA): the deterministic gap integral.

On the good set of the far and near force families (`TrjFarStmt`, `TrjNearStmt` at the final time), the time integral
over `[0,T]` of the particle gap `∑_i |F_i - E_t(X_i)|` along the flow is at most `(Cfr + Cnr) N D`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Classical Finset Topology
open scoped ENNReal

/-- The real gap sum along the flow of `Z`, at time `u`. -/
noncomputable def fli_G {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (Z : Config N) (u : ℝ) : ℝ :=
  ∑ i : Fin N, ‖newtonForce ζ β (particleFlow ζ β u Z) i - ChaosF.E f u (particleFlow ζ β u Z i).1‖

/-- A null complement and a pointwise bound on the good set give the bound by the bad set. -/
theorem fli_meas {N : ℕ} (μ : Measure (Config N)) (X : ENNReal) (I : Config N → ENNReal) (Q : Config N → Prop)
    (G : Set (Config N)) (hsub : ∀ Z ∈ G, Q Z → I Z ≤ X) (hG : μ Gᶜ = 0) :
    μ {Z | X < I Z} ≤ μ {Z | ¬ Q Z} := by
  calc μ {Z | X < I Z} ≤ μ ({Z | ¬ Q Z} ∪ Gᶜ) := by
        apply measure_mono
        intro Z hZ
        by_cases hg : Z ∈ G
        · left
          by_contra hq
          exact absurd (hsub Z hg (not_not.1 hq)) (not_le.2 (show X < I Z from hZ))
        · exact Or.inr hg
    _ ≤ μ {Z | ¬ Q Z} + μ Gᶜ := measure_union_le _ _
    _ = μ {Z | ¬ Q Z} := by rw [hG, add_zero]

theorem fli_gap_le (ζ : ℝ → ℝ) (hζ : ContinuousOn ζ (Ici 0)) (β : ℝ) (T pad Cf cf : ℝ) (hT : 0 < T)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f) (N : ℕ) (hN : 1 ≤ N) (Z : Config N)
    (hZ : Z ∈ goodInitial ζ β) (Cfr Cnr : ℝ)
    (hFar : intervalIntegral (fun u : ℝ => ∑ i : Fin N,
      ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)
        - ChaosF.E f u (particleFlow ζ β u Z i).1‖) 0 T volume ≤ Cfr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hNear : intervalIntegral (fun u : ℝ => ∑ i : Fin N,
      ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
        charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖) 0 T volume
      ≤ Cnr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) :
    ∫⁻ t in Icc 0 T, flx_gap ζ β f t (particleFlow ζ β t Z) ≤
      ENNReal.ofReal ((Cfr + Cnr) * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hNpos _
  have hc0 : 0 ≤ charge N := by unfold charge; positivity
  obtain ⟨-, hdist, hder⟩ := trt_flow_spec ζ β hZ
  have hγc : Continuous fun u => particleFlow ζ β u Z :=
    continuous_iff_continuousAt.2 fun u => (hder u).continuousAt
  have hγi : ∀ k : Fin N, Continuous fun u => particleFlow ζ β u Z k := fun k => (continuous_apply k).comp hγc
  have hxc : ∀ i j : Fin N, Continuous fun u => (particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1 :=
    fun i j => ((continuous_fst.comp (hγi i)).sub (continuous_fst.comp (hγi j)))
  have hKc : ∀ i j : Fin N, i ≠ j → Continuous fun u =>
      coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) := fun i j hij =>
    continuous_iff_continuousAt.2 fun u =>
      ContinuousAt.comp (f := fun u => (particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)
        (coreForce_contAt hζ hε (sub_ne_zero.2 (hdist u i j hij))) (hxc i j).continuousAt
  have hFc : ∀ i, Continuous fun u => CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i :=
    fun i => trt_force_cont hζ hε hγc hdist i
  have hEi : ∀ i : Fin N, ContinuousOn (fun u => ChaosF.E f u (particleFlow ζ β u Z i).1) (Icc 0 T) := fun i =>
    trt_E_cont hf hT (p := fun u => (particleFlow ζ β u Z i).1) (continuous_fst.comp (hγi i)).continuousOn
  have hgI : ∀ i : Fin N, ContinuousOn (fun u => ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i
      - ChaosF.E f u (particleFlow ζ β u Z i).1‖) (Icc 0 T) :=
    fun i => ((hFc i).continuousOn.sub (hEi i)).norm
  have hcI : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc 0 T) → IntervalIntegrable F volume 0 T := fun hF =>
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hT.le]; exact hF)
  have hpf : ∀ u (i : Fin N), newtonForce ζ β (particleFlow ζ β u Z) i =
      charge N • ∑ j ∈ Finset.univ.erase i, coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) :=
    fun _ _ => rfl
  -- (a) the lintegrand is the ofReal of the real gap sum
  have hgap : ∀ t : ℝ, flx_gap ζ β f t (particleFlow ζ β t Z) = ENNReal.ofReal (fli_G ζ β f Z t) := by
    intro t
    unfold flx_gap fli_G
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ENNReal.ofReal, ← coe_nnNorm, Real.toNNReal_coe]
  -- (b) pointwise domination by the far and the near parts
  have hdom : ∀ u : ℝ, fli_G ζ β f Z u ≤
      (∑ i : Fin N, ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)
        - ChaosF.E f u (particleFlow ζ β u Z i).1‖) +
      ∑ i : Fin N, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
          charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖ := by
    intro u
    unfold fli_G
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h := trt_force_bound (charge N) hc0 (Finset.univ.erase i)
      (fun j => coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1))
      (ChaosF.E f u (particleFlow ζ β u Z i).1)
      (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖)
      (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ)))
      (fun j => not_le.symm)
    rw [hpf u i]
    simp only [Finset.smul_sum] at h ⊢
    exact h
  -- (c) integrability of the gap sum, and of the far and near parts, on [0,T]
  have hGI : IntervalIntegrable (fli_G ζ β f Z) volume 0 T :=
    hcI (continuousOn_finsetSum _ fun i _ => hgI i)
  have hFarI : IntervalIntegrable (fun u : ℝ => ∑ i : Fin N,
      ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)
        - ChaosF.E f u (particleFlow ζ β u Z i).1‖) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    refine integrable_finsetSum _ fun i _ => ?_
    have hF : ∀ j ∈ Finset.univ.erase i, Continuous fun u =>
        charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) := by
      intro j hj
      exact Continuous.const_smul (hKc i j (Finset.ne_of_mem_erase hj).symm) (charge N)
    have hP : ∀ j ∈ Finset.univ.erase i, MeasurableSet {u : ℝ | (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖} := by
      intro j _
      exact measurableSet_le measurable_const (continuous_norm.comp (hxc i j)).measurable
    have hS := trt_integrableOn_filter (E' := Pos) (a := 0) (b := T)
      (fun u j => charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1))
      (fun u j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖) (Finset.univ.erase i) hF hP
    exact (hS.sub (hEi i).integrableOn_Icc).norm
  have hNearI : IntervalIntegrable (fun u : ℝ => ∑ i : Fin N,
      ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
        charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    refine integrable_finsetSum _ fun i _ => ?_
    have hF : ∀ j ∈ Finset.univ.erase i, Continuous fun u =>
        charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖ := by
      intro j hj
      exact continuous_const.mul (continuous_norm.comp (hKc i j (Finset.ne_of_mem_erase hj).symm))
    have hP : ∀ j ∈ Finset.univ.erase i, MeasurableSet {u : ℝ | ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))} := by
      intro j _
      exact measurableSet_lt (continuous_norm.comp (hxc i j)).measurable measurable_const
    exact trt_integrableOn_filter (E' := ℝ) (a := 0) (b := T)
      (fun u j => charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖)
      (fun u j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))) (Finset.univ.erase i) hF hP
  -- (d) the lintegral over `Icc 0 T` is the ofReal of the Bochner integral
  have hIntOn : IntegrableOn (fli_G ζ β f Z) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 hGI
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc 0 T)] fli_G ζ β f Z :=
    ae_of_all _ (fun u => Finset.sum_nonneg (fun i _ => norm_nonneg _))
  have hL : ∫⁻ t in Icc 0 T, flx_gap ζ β f t (particleFlow ζ β t Z) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..T, fli_G ζ β f Z u) := by
    have hIcc : ∫ u in (0 : ℝ)..T, fli_G ζ β f Z u = ∫ u in Icc 0 T, fli_G ζ β f Z u := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]
    rw [hIcc, ofReal_integral_eq_lintegral_ofReal hIntOn hnn]
    exact lintegral_congr (fun t => hgap t)
  -- (e) the Bochner bound
  have hI : ∫ u in (0 : ℝ)..T, fli_G ζ β f Z u ≤ (Cfr + Cnr) * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    calc ∫ u in (0 : ℝ)..T, fli_G ζ β f Z u
        ≤ ∫ u in (0 : ℝ)..T, ((∑ i : Fin N, ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)
        - ChaosF.E f u (particleFlow ζ β u Z i).1‖) +
      ∑ i : Fin N, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
          charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖) :=
          intervalIntegral.integral_mono_on hT.le hGI (hFarI.add hNearI) (fun u _ => hdom u)
      _ = (∫ u in (0 : ℝ)..T, ∑ i : Fin N, ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)
        - ChaosF.E f u (particleFlow ζ β u Z i).1‖) +
          ∫ u in (0 : ℝ)..T, ∑ i : Fin N, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
          charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖ :=
          intervalIntegral.integral_add hFarI hNearI
      _ ≤ Cfr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) + Cnr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
          add_le_add hFar hNear
      _ = (Cfr + Cnr) * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
  rw [hL]
  exact ENNReal.ofReal_le_ofReal hI

end ChaosF.Proofs
