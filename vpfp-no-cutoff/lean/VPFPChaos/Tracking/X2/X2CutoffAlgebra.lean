module

public import VPFPChaos.Tracking.X2.X2GenKChain
public import VPFPChaos.Tracking.X2.MartingaleGrad
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# X2: open separated boxes, neighbourhood congruence and cutoff rates

We introduce the open separated box `trkX2_OpenBox` on which the compact cuts
agree with the square roots on a whole neighbourhood.  Consequently the Dynkin
generator of a cut agrees on the open box with that of the true square root,
and the exponential chain-rule rate is bounded using the carré-du-champ
estimates of `MartingaleGrad.lean`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory Set Classical Filter Topology
open InnerProductSpace
open scoped NNReal ENNReal

/-! ### Open separated boxes -/

/-- Open separated bounded box in phase space. -/
def trkX2_OpenBox (N : ℕ) (R M ρ : ℝ) (z : Config N) : Prop :=
  (∀ i, ‖(z i).1‖ < R) ∧ (∀ i, ‖(z i).2‖ < M) ∧
    (∀ i j, i ≠ j → 2 * ρ < ‖(z i).1 - (z j).1‖)

lemma trkX2_openBox_subset_goodBox {N : ℕ} {R M ρ : ℝ} {z : Config N}
    (hz : trkX2_OpenBox N R M ρ z) : trkX2_GoodBox N R M ρ z :=
  ⟨fun i => (hz.1 i).le, fun i => (hz.2.1 i).le,
    fun i j hij => (hz.2.2 i j hij).le⟩

lemma trkX2_openBox_eventually_goodBox {N : ℕ} {R M ρ : ℝ} {z : Config N}
    (hz : trkX2_OpenBox N R M ρ z) :
    ∀ᶠ y in 𝓝 z, trkX2_GoodBox N R M ρ y := by
  have hx : ∀ᶠ y : Config N in 𝓝 z, ∀ i, ‖(y i).1‖ ≤ R := by
    refine Filter.eventually_all.2 fun i => ?_
    have hcont : Continuous fun y : Config N => ‖(y i).1‖ :=
      (trkX2_projX N i).continuous.norm
    exact (hcont.continuousAt.eventually_lt continuousAt_const (hz.1 i)).mono
      fun y hy => le_of_lt hy
  have hv : ∀ᶠ y : Config N in 𝓝 z, ∀ i, ‖(y i).2‖ ≤ M := by
    refine Filter.eventually_all.2 fun i => ?_
    have hcont : Continuous fun y : Config N => ‖(y i).2‖ :=
      (trkX2_projV N i).continuous.norm
    exact (hcont.continuousAt.eventually_lt continuousAt_const (hz.2.1 i)).mono
      fun y hy => le_of_lt hy
  have hsep : ∀ᶠ y : Config N in 𝓝 z,
      ∀ i j, i ≠ j → 2 * ρ ≤ ‖(y i).1 - (y j).1‖ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      exact Eventually.of_forall fun y h => absurd rfl h
    · have hcont : Continuous fun y : Config N => ‖(y i).1 - (y j).1‖ :=
        ((trkX2_projX N i) - (trkX2_projX N j)).continuous.norm
      exact (continuousAt_const.eventually_lt hcont.continuousAt (hz.2.2 i j hij)).mono
        fun y hy _ => le_of_lt hy
  filter_upwards [hx, hv, hsep] with y hyx hyv hys
  exact ⟨hyx, hyv, hys⟩

/-- On an open box the component cut equals the square root on a neighbourhood. -/
lemma trkX2_Hcut_eventuallyEq_sqrt (N : ℕ) (J : Finset (Fin N)) {ρ M R : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hρ : 0 < ρ) {z : Config N}
    (hz : trkX2_OpenBox N R M ρ z) :
    trkX2_Hcut N J ρ M R =ᶠ[𝓝 z] fun y => Real.sqrt (trkX2_H N J y) := by
  filter_upwards [trkX2_openBox_eventually_goodBox hz] with y hy
  exact trkX2_Hcut_eq_sqrt N J hR hM hρ hy

/-- On an open box the energy cut equals the square root on a neighbourhood. -/
lemma trkX2_Ecut_eventuallyEq_sqrt (N : ℕ) {ρ M R : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hρ : 0 < ρ) {z : Config N}
    (hz : trkX2_OpenBox N R M ρ z) :
    trkX2_Ecut N ρ M R =ᶠ[𝓝 z] fun y => Real.sqrt (1 + trkX2_energyR N y) := by
  filter_upwards [trkX2_openBox_eventually_goodBox hz] with y hy
  exact trkX2_Ecut_eq_sqrt N hR hM hρ hy

/-! ### Neighbourhood congruence of `genK` -/

/-- Position-slice gradients agree when the configuration functions agree near `z`. -/
lemma trkX2_gradient_sliceX_congr {k : ℕ} {g f : (Fin k → Phase) → ℝ} {z : Fin k → Phase}
    (h : g =ᶠ[𝓝 z] f) (i : Fin k) :
    gradient (fun x : Pos => g (Function.update z i (x, (z i).2))) (z i).1 =
      gradient (fun x : Pos => f (Function.update z i (x, (z i).2))) (z i).1 := by
  have hcont : Continuous fun x : Pos => Function.update z i (x, (z i).2) := by
    have heq : (fun x : Pos => Function.update z i (x, (z i).2)) =
        fun x : Pos => z + VPFPChaos.Dynkin.slotCLM i (((x, (z i).2) : Phase) + -(z i)) := by
      funext x; rw [VPFPChaos.Dynkin.update_eq_add_slotCLM]
    rw [heq]
    exact continuous_const.add ((VPFPChaos.Dynkin.slotCLM i).continuous.comp
      ((continuous_id.prodMk continuous_const).add continuous_const))
  have hz0 : (fun x : Pos => Function.update z i (x, (z i).2)) (z i).1 = z := by
    simp [Function.update_eq_self]
  have h' : ∀ᶠ y in 𝓝 ((fun x : Pos => Function.update z i (x, (z i).2)) (z i).1),
      g y = f y := by rw [hz0]; exact h
  have hf : (fun x : Pos => g (Function.update z i (x, (z i).2))) =ᶠ[𝓝 (z i).1]
      fun x : Pos => f (Function.update z i (x, (z i).2)) :=
    hcont.continuousAt.eventually h' 
  refine ext_inner_left ℝ fun c => ?_
  rw [trkX2_inner_gradient_eq, trkX2_inner_gradient_eq, hf.fderiv_eq]

/-- Velocity-slice gradients agree when the configuration functions agree near `z`. -/
lemma trkX2_gradient_sliceV_congr {k : ℕ} {g f : (Fin k → Phase) → ℝ} {z : Fin k → Phase}
    (h : g =ᶠ[𝓝 z] f) (i : Fin k) :
    gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2 =
      gradient (fun v : Pos => f (Function.update z i ((z i).1, v))) (z i).2 := by
  have hcont : Continuous fun v : Pos => Function.update z i ((z i).1, v) := by
    have heq : (fun v : Pos => Function.update z i ((z i).1, v)) =
        fun v : Pos => z + VPFPChaos.Dynkin.sliceCLM i (v + -(z i).2) := by
      funext v; rw [VPFPChaos.Dynkin.update_eq_add_sliceCLM]
    rw [heq]
    exact continuous_const.add ((VPFPChaos.Dynkin.sliceCLM i).continuous.comp
      (continuous_id.add continuous_const))
  have hz0 : (fun v : Pos => Function.update z i ((z i).1, v)) (z i).2 = z := by
    simp [Function.update_eq_self]
  have h' : ∀ᶠ y in 𝓝 ((fun v : Pos => Function.update z i ((z i).1, v)) (z i).2),
      g y = f y := by rw [hz0]; exact h
  have hf : (fun v : Pos => g (Function.update z i ((z i).1, v))) =ᶠ[𝓝 (z i).2]
      fun v : Pos => f (Function.update z i ((z i).1, v)) :=
    hcont.continuousAt.eventually h' 
  refine ext_inner_left ℝ fun c => ?_
  rw [trkX2_inner_gradient_eq, trkX2_inner_gradient_eq, hf.fderiv_eq]

/-- The generator is congruent under neighbourhood equality. -/
lemma trkX2_cut_genK_congr_nhds {k : ℕ} (σ : ℝ) {g f : (Fin k → Phase) → ℝ}
    {z : Fin k → Phase} (h : g =ᶠ[𝓝 z] f) (β : Fin k → Pos) :
    VPFPChaos.Dynkin.genK σ g z β = VPFPChaos.Dynkin.genK σ f z β := by
  unfold VPFPChaos.Dynkin.genK
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trkX2_gradient_sliceX_congr h i, trkX2_gradient_sliceV_congr h i]
  have hcont : Continuous fun v : Pos => Function.update z i ((z i).1, v) := by
    have heq : (fun v : Pos => Function.update z i ((z i).1, v)) =
        fun v : Pos => z + VPFPChaos.Dynkin.sliceCLM i (v + -(z i).2) := by
      funext v; rw [VPFPChaos.Dynkin.update_eq_add_sliceCLM]
    rw [heq]
    exact continuous_const.add ((VPFPChaos.Dynkin.sliceCLM i).continuous.comp
      (continuous_id.add continuous_const))
  have hz0 : (fun v : Pos => Function.update z i ((z i).1, v)) (z i).2 = z := by
    simp [Function.update_eq_self]
  have h' : ∀ᶠ y in 𝓝 ((fun v : Pos => Function.update z i ((z i).1, v)) (z i).2),
      g y = f y := by rw [hz0]; exact h
  have hf : (fun v : Pos => g (Function.update z i ((z i).1, v))) =ᶠ[𝓝 (z i).2]
      fun v : Pos => f (Function.update z i ((z i).1, v)) :=
    hcont.continuousAt.eventually h' 
  have hlap_eq : Laplacian.laplacian (fun v => g (Function.update z i ((z i).1, v))) (z i).2 =
      Laplacian.laplacian (fun v => f (Function.update z i ((z i).1, v))) (z i).2 :=
    (laplacian_congr_nhds hf).eq_of_nhds
  rw [hlap_eq]

/-! ### Exponential rates of the cuts -/

/-- The chain-rule rate of the component cut `exp (lam * trkX2_Hcut)`. -/
noncomputable def trkX2_rateH (N : ℕ) (J : Finset (Fin N)) (ρ M R : ℝ) (σ lam : ℝ)
    (z : Config N) (β : Fin N → Pos) : ℝ :=
  lam * VPFPChaos.Dynkin.genK σ (trkX2_Hcut N J ρ M R) z β
    + σ * lam ^ 2 * ∑ i : Fin N,
      ‖gradient (fun v : Pos => trkX2_Hcut N J ρ M R
        (Function.update z i ((z i).1, v))) (z i).2‖ ^ 2

/-- The chain-rule rate of the energy cut `exp (lam * trkX2_Ecut)`. -/
noncomputable def trkX2_rateE (N : ℕ) (ρ M R : ℝ) (σ lam : ℝ)
    (z : Config N) (β : Fin N → Pos) : ℝ :=
  lam * VPFPChaos.Dynkin.genK σ (trkX2_Ecut N ρ M R) z β
    + σ * lam ^ 2 * ∑ i : Fin N,
      ‖gradient (fun v : Pos => trkX2_Ecut N ρ M R
        (Function.update z i ((z i).1, v))) (z i).2‖ ^ 2

/-- Chain rule: the generator of an exponential cut is the rate times the cut. -/
lemma trkX2_genK_expCut_H (N : ℕ) (J : Finset (Fin N)) {ρ M R : ℝ} (hρ : 0 < ρ)
    (σ lam : ℝ) (z : Config N) (β : Fin N → Pos) :
    VPFPChaos.Dynkin.genK σ (trkX2_expCut (trkX2_Hcut N J ρ M R) lam) z β
      = trkX2_rateH N J ρ M R σ lam z β *
          trkX2_expCut (trkX2_Hcut N J ρ M R) lam z := by
  unfold trkX2_expCut trkX2_rateH
  rw [trkX2_genK_exp σ lam
    ((trkX2_Hcut_contDiff N J hρ).of_le (by simp)) z β]
  ring

/-- Chain rule for the energy cut. -/
lemma trkX2_genK_expCut_E (N : ℕ) {ρ M R : ℝ} (hρ : 0 < ρ)
    (σ lam : ℝ) (z : Config N) (β : Fin N → Pos) :
    VPFPChaos.Dynkin.genK σ (trkX2_expCut (trkX2_Ecut N ρ M R) lam) z β
      = trkX2_rateE N ρ M R σ lam z β *
          trkX2_expCut (trkX2_Ecut N ρ M R) lam z := by
  unfold trkX2_expCut trkX2_rateE
  rw [trkX2_genK_exp σ lam
    ((trkX2_Ecut_contDiff N hρ).of_le (by simp)) z β]
  ring

/-- On the open box the component rate is the true `sqrt(H_J)` rate. -/
lemma trkX2_rateH_eq_openBox (N : ℕ) (J : Finset (Fin N)) {ρ M R : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hρ : 0 < ρ) {z : Config N}
    (hz : trkX2_OpenBox N R M ρ z) (σ lam : ℝ) (β : Fin N → Pos) :
    trkX2_rateH N J ρ M R σ lam z β =
      lam * VPFPChaos.Dynkin.genK σ (fun y => Real.sqrt (trkX2_H N J y)) z β
        + σ * lam ^ 2 * ∑ i : Fin N,
          ‖gradient (fun v : Pos => Real.sqrt (trkX2_H N J
            (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 := by
  have hcut := trkX2_Hcut_eventuallyEq_sqrt N J hR hM hρ hz
  unfold trkX2_rateH
  rw [trkX2_cut_genK_congr_nhds σ hcut β]
  have hsum : (∑ i : Fin N,
      ‖gradient (fun v : Pos => trkX2_Hcut N J ρ M R
        (Function.update z i ((z i).1, v))) (z i).2‖ ^ 2)
      = ∑ i : Fin N,
        ‖gradient (fun v : Pos => Real.sqrt (trkX2_H N J
          (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trkX2_gradient_sliceV_congr hcut i]
  rw [hsum]

/-- On the open box the energy rate is the true `sqrt(1+E)` rate. -/
lemma trkX2_rateE_eq_openBox (N : ℕ) {ρ M R : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hρ : 0 < ρ) {z : Config N}
    (hz : trkX2_OpenBox N R M ρ z) (σ lam : ℝ) (β : Fin N → Pos) :
    trkX2_rateE N ρ M R σ lam z β =
      lam * VPFPChaos.Dynkin.genK σ (fun y => Real.sqrt (1 + trkX2_energyR N y)) z β
        + σ * lam ^ 2 * ∑ i : Fin N,
          ‖gradient (fun v : Pos => Real.sqrt (1 + trkX2_energyR N
            (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 := by
  have hcut := trkX2_Ecut_eventuallyEq_sqrt N hR hM hρ hz
  unfold trkX2_rateE
  rw [trkX2_cut_genK_congr_nhds σ hcut β]
  have hsum : (∑ i : Fin N,
      ‖gradient (fun v : Pos => trkX2_Ecut N ρ M R
        (Function.update z i ((z i).1, v))) (z i).2‖ ^ 2)
      = ∑ i : Fin N,
        ‖gradient (fun v : Pos => Real.sqrt (1 + trkX2_energyR N
          (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trkX2_gradient_sliceV_congr hcut i]
  rw [hsum]

/-- Carré-du-champ bound for the component rate's quadratic term. -/
lemma trkX2_rateH_quad_le (N : ℕ) (J : Finset (Fin N)) {ρ M R : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hρ : 0 < ρ) {z : Config N}
    (hz : trkX2_OpenBox N R M ρ z) {σ : ℝ} (hσ : 0 ≤ σ) {lam : ℝ} :
    σ * lam ^ 2 * ∑ i : Fin N,
        ‖gradient (fun v : Pos => Real.sqrt (trkX2_H N J
          (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 ≤ σ * lam ^ 2 := by
  have hnn : 0 ≤ σ * lam ^ 2 := mul_nonneg hσ (sq_nonneg lam)
  calc σ * lam ^ 2 * ∑ i : Fin N,
        ‖gradient (fun v : Pos => Real.sqrt (trkX2_H N J
          (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
      ≤ σ * lam ^ 2 * 1 := mul_le_mul_of_nonneg_left (trkX2_carreDuChamp_H_le N J z) hnn
    _ = σ * lam ^ 2 := mul_one _

/-- Carré-du-champ bound for the energy rate's quadratic term: at most `σ lam^2 / N`. -/
lemma trkX2_rateE_quad_le (N : ℕ) (hN : 0 < N) {ρ M R : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hρ : 0 < ρ) {z : Config N}
    (hz : trkX2_OpenBox N R M ρ z) {σ : ℝ} (hσ : 0 ≤ σ) {lam : ℝ} :
    σ * lam ^ 2 * ∑ i : Fin N,
        ‖gradient (fun v : Pos => Real.sqrt (1 + trkX2_energyR N
          (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 ≤ σ * lam ^ 2 / (N : ℝ) := by
  have hnn : 0 ≤ σ * lam ^ 2 := mul_nonneg hσ (sq_nonneg lam)
  calc σ * lam ^ 2 * ∑ i : Fin N,
        ‖gradient (fun v : Pos => Real.sqrt (1 + trkX2_energyR N
          (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
      ≤ σ * lam ^ 2 * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (trkX2_carreDuChamp_energy_le hN z) hnn
    _ = σ * lam ^ 2 / (N : ℝ) := by ring

end VPFPChaos.Tracking.X2
