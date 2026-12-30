module
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvGainAll01

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJetDiff

/-!
# The all-order convolution-gain theorem and its time-dependent form
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos
lemma continuous_regConvJet_family {ι : Type} [TopologicalSpace ι] [FirstCountableTopology ι]
    {α R : ℝ} (hα : 1 < α) (hR : 0 < R) {j : ℕ}
    {Φ : ι → Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦjoint : Continuous (fun p : ι × Pos => Φ p.1 p.2))
    (hΦd : ∀ (i : ι) (y : Pos), ‖Φ i y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    Continuous (fun p : ι × Pos => regConvJet α R j (Φ p.1) p.2) := by
  obtain ⟨B, hB0, hB⟩ := exists_spRegKernel_bound hα hR
  let bound : Pos → ℝ := fun y => C * B * Real.exp (-(c * ‖y‖))
  have hb_int : Integrable bound volume :=
    (spExp_integrable_exp_neg_norm hc).const_mul (C * B)
  have hcont_on : ContinuousOn (fun p : ι × Pos => ∫ y : Pos,
      jetSmul j (Φ p.1 y) (spRegKernel α R (p.2 - y))) (Set.univ : Set (ι × Pos)) := by
    refine continuousOn_of_dominated (μ := (volume : Measure Pos)) (X := ι × Pos)
      (G := Pos [×j]→L[ℝ] Pos)
      (F := fun p y => jetSmul j (Φ p.1 y) (spRegKernel α R (p.2 - y)))
      (bound := bound) (s := Set.univ) ?_ ?_ hb_int ?_
    · intro p _
      have hcont_y : Continuous (fun y : Pos =>
          jetSmul j (Φ p.1 y) (spRegKernel α R (p.2 - y))) := by
        have h1 : Continuous (fun y : Pos => Φ p.1 y) :=
          hΦjoint.comp (continuous_const.prodMk continuous_id)
        have h2 : Continuous (fun y : Pos => spRegKernel α R (p.2 - y)) :=
          (spRegKernel_contDiff (α := α) (R := R) hα).continuous.comp
            (continuous_const.sub continuous_id)
        exact (continuous_jetSmul j).comp (h1.prodMk h2)
      exact aestronglyMeasurable_of_continuousOn_compl_null hcont_y.continuousOn
        MeasurableSet.univ (by simp)
    · intro p _
      filter_upwards with y
      rw [norm_jetSmul]
      calc ‖Φ p.1 y‖ * ‖spRegKernel α R (p.2 - y)‖
          ≤ (C * Real.exp (-(c * ‖y‖))) * B :=
            mul_le_mul (hΦd p.1 y) (hB (p.2 - y)) (norm_nonneg _)
              (mul_nonneg hC0 (Real.exp_pos _).le)
        _ = bound y := by simp only [bound]; ring
    · refine Filter.Eventually.of_forall fun y => ?_
      have h1 : Continuous (fun p : ι × Pos => Φ p.1 y) :=
        hΦjoint.comp (continuous_fst.prodMk continuous_const)
      have h2 : Continuous (fun p : ι × Pos => spRegKernel α R (p.2 - y)) :=
        (spRegKernel_contDiff (α := α) (R := R) hα).continuous.comp
          (continuous_snd.sub continuous_const)
      have hcomp : Continuous ((fun q : (Pos [×j]→L[ℝ] ℝ) × Pos =>
          jetSmul j q.1 q.2) ∘ (fun p : ι × Pos => (Φ p.1 y, spRegKernel α R (p.2 - y)))) :=
        (continuous_jetSmul j).comp (h1.prodMk h2)
      simpa [Function.comp_def] using hcomp
  simpa [regConvJet] using hcont_on

lemma continuous_regDConvJetML_family {ι : Type} [TopologicalSpace ι] [FirstCountableTopology ι]
    {α R : ℝ} (hα : 1 < α) (hR : 0 < R) {j : ℕ}
    {Φ : ι → Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦjoint : Continuous (fun p : ι × Pos => Φ p.1 p.2))
    (hΦd : ∀ (i : ι) (y : Pos), ‖Φ i y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    Continuous (fun p : ι × Pos => regDConvJetML α R j (Φ p.1) p.2) := by
  let B : ℝ := spRkFarDerivC α hα * R ^ (-(1 + α))
  have hB0 : 0 ≤ B := mul_nonneg (spRkFarDerivC_spec α hα).1 (Real.rpow_nonneg hR.le _)
  let bound : Pos → ℝ := fun y => C * B * Real.exp (-(c * ‖y‖))
  have hb_int : Integrable bound volume :=
    (spExp_integrable_exp_neg_norm hc).const_mul (C * B)
  have hfKc : Continuous (fun z : Pos => fderiv ℝ (spRegKernel α R) z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv (by simp)
  have hcont_on : ContinuousOn (fun p : ι × Pos => ∫ y : Pos,
      kernelJetDeriv j (Φ p.1 y) (fderiv ℝ (spRegKernel α R) (p.2 - y)))
      (Set.univ : Set (ι × Pos)) := by
    refine continuousOn_of_dominated (μ := (volume : Measure Pos)) (X := ι × Pos)
      (G := Pos [×(j + 1)]→L[ℝ] Pos)
      (F := fun p y => kernelJetDeriv j (Φ p.1 y)
        (fderiv ℝ (spRegKernel α R) (p.2 - y)))
      (bound := bound) (s := Set.univ) ?_ ?_ hb_int ?_
    · intro p _
      have hcont_y : Continuous (fun y : Pos =>
          kernelJetDeriv j (Φ p.1 y) (fderiv ℝ (spRegKernel α R) (p.2 - y))) := by
        have h1 : Continuous (fun y : Pos => Φ p.1 y) :=
          hΦjoint.comp (continuous_const.prodMk continuous_id)
        have h2 : Continuous (fun y : Pos => fderiv ℝ (spRegKernel α R) (p.2 - y)) :=
          hfKc.comp (continuous_const.sub continuous_id)
        have hcomp : Continuous ((fun q : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
            kernelJetDeriv j q.1 q.2) ∘
            (fun y : Pos => (Φ p.1 y, fderiv ℝ (spRegKernel α R) (p.2 - y)))) :=
          (continuous_kernelJetDeriv j).comp (h1.prodMk h2)
        simpa [Function.comp_def] using hcomp
      exact aestronglyMeasurable_of_continuousOn_compl_null hcont_y.continuousOn
        MeasurableSet.univ (by simp)
    · intro p _
      filter_upwards with y
      calc ‖kernelJetDeriv j (Φ p.1 y) (fderiv ℝ (spRegKernel α R) (p.2 - y))‖
          ≤ ‖Φ p.1 y‖ * ‖fderiv ℝ (spRegKernel α R) (p.2 - y)‖ := norm_kernelJetDeriv_le _ _
        _ ≤ (C * Real.exp (-(c * ‖y‖))) * B :=
            mul_le_mul (hΦd p.1 y) (spRegKernel_fderiv_bound hα hR (p.2 - y))
              (norm_nonneg _) (mul_nonneg hC0 (Real.exp_pos _).le)
        _ = bound y := by simp only [bound]; ring
    · refine Filter.Eventually.of_forall fun y => ?_
      have h1 : Continuous (fun p : ι × Pos => Φ p.1 y) :=
        hΦjoint.comp (continuous_fst.prodMk continuous_const)
      have h2 : Continuous (fun p : ι × Pos => fderiv ℝ (spRegKernel α R) (p.2 - y)) :=
        hfKc.comp (continuous_snd.sub continuous_const)
      have hcomp : Continuous ((fun q : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
          kernelJetDeriv j q.1 q.2) ∘
          (fun p : ι × Pos => (Φ p.1 y, fderiv ℝ (spRegKernel α R) (p.2 - y)))) :=
        (continuous_kernelJetDeriv j).comp (h1.prodMk h2)
      simpa [Function.comp_def] using hcomp
  simpa [regDConvJetML] using hcont_on

set_option maxHeartbeats 600000 in
theorem spConv_jets_uniform {ι : Type} [PseudoMetricSpace ι]
    {α : ℝ} (hα : 1 < α) (hα2 : α < 2) {m : ℕ}
    {ρ : ι → Pos → ℝ}
    (hcd : ∀ i : ι, ContDiff ℝ m (ρ i))
    (hdec : ∀ j ≤ m, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (i : ι) (y : Pos),
      ‖iteratedFDeriv ℝ j (ρ i) y‖ ≤ C * Real.exp (-(c * ‖y‖)))
    (hjoint : ∀ j ≤ m, Continuous (fun p : ι × Pos =>
      iteratedFDeriv ℝ j (ρ p.1) p.2)) :
    (∀ i : ι, ContDiff ℝ (m + 1) (spConv α (ρ i))) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ j ≤ m + 1, ∀ (i : ι) (x : Pos),
      ‖iteratedFDeriv ℝ j (spConv α (ρ i)) x‖ ≤ K) ∧
    (∀ j ≤ m + 1, Continuous (fun p : ι × Pos =>
      iteratedFDeriv ℝ j (spConv α (ρ p.1)) p.2)) := by
  have hcd_succ : ∀ i : ι, ContDiff ℝ (m + 1) (spConv α (ρ i)) := by
    intro i
    exact spConv_contDiff_of_jets hα hα2 (hcd i) (fun j hj => by
      obtain ⟨C, c, hC0, hc, hd⟩ := hdec j hj
      exact ⟨C, c, hC0, hc, fun y => hd i y⟩)
  have hcont_conv : ∀ j ≤ m, Continuous (fun p : ι × Pos =>
      iteratedFDeriv ℝ j (spConv α (ρ p.1)) p.2) := by
    intro j hj
    obtain ⟨C, c, hC0, hc, hd⟩ := hdec j hj
    have hΦjoint : Continuous (fun p : ι × Pos => iteratedFDeriv ℝ j (ρ p.1) p.2) :=
      hjoint j hj
    have hfun : (fun p : ι × Pos => iteratedFDeriv ℝ j (spConv α (ρ p.1)) p.2) =
        fun p : ι × Pos => convJet α j (fun y => iteratedFDeriv ℝ j (ρ p.1) y) p.2 := by
      funext p
      have hEq := spConv_iteratedFDeriv hα hα2 (m := j) (ρ := ρ p.1)
        ((hcd p.1).of_le (by exact_mod_cast hj))
        (fun k hk => by
          obtain ⟨Ck, ck, hCk0, hck, hdk⟩ := hdec k (le_trans hk hj)
          exact ⟨Ck, ck, hCk0, hck, fun y => hdk p.1 y⟩)
      exact congrFun (hEq.1 j le_rfl) p.2
    rw [hfun]
    -- uniform approximation in the family
    have hden : 0 < 3 - α := by linarith
    have hpow := spEps_rpow_tendsto_zero (p := 3 - α) hden
    have hconst : Tendsto (fun n : ℕ =>
        (C * 2 * (4 * Real.pi / (3 - α))) * (3 * spEps n) ^ (3 - α))
        atTop (𝓝 ((C * 2 * (4 * Real.pi / (3 - α))) * 0)) := hpow.const_mul _
    have htend : Tendsto (fun n : ℕ =>
        C * 2 * (4 * Real.pi * (3 * spEps n) ^ (3 - α) / (3 - α))) atTop (𝓝 0) := by
      have h0 : (C * 2 * (4 * Real.pi / (3 - α))) * 0 = 0 := mul_zero _
      rw [h0] at hconst
      refine hconst.congr fun n => ?_
      ring
    have hunif : TendstoUniformly (fun n : ℕ => fun p : ι × Pos =>
        regConvJet α (spEps n) j (fun y => iteratedFDeriv ℝ j (ρ p.1) y) p.2)
        (fun p : ι × Pos => convJet α j (fun y => iteratedFDeriv ℝ j (ρ p.1) y) p.2) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hev := (Metric.tendsto_nhds.mp htend) ε hε
      filter_upwards [hev] with n hn
      intro p
      have hΦc_p : Continuous (fun y : Pos => iteratedFDeriv ℝ j (ρ p.1) y) := by
        have h := (hjoint j hj).comp (f := fun y : Pos => (p.1, y))
          (continuous_const.prodMk continuous_id)
        simpa [Function.comp_def] using h
      have hb0 : 0 ≤ C * 2 * (4 * Real.pi * (3 * spEps n) ^ (3 - α) / (3 - α)) := by
        have hbase : 0 ≤ 3 * spEps n := mul_nonneg (by norm_num) (spEps_pos n).le
        have hr : 0 ≤ (3 * spEps n) ^ (3 - α) := Real.rpow_nonneg hbase _
        have hpi : 0 ≤ Real.pi := Real.pi_pos.le
        have hdenpos : 0 < 3 - α := by linarith
        positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
      rw [dist_eq_norm]
      calc ‖convJet α j (fun y => iteratedFDeriv ℝ j (ρ p.1) y) p.2 -
            regConvJet α (spEps n) j (fun y => iteratedFDeriv ℝ j (ρ p.1) y) p.2‖
          ≤ C * 2 * (4 * Real.pi * (3 * spEps n) ^ (3 - α) / (3 - α)) :=
            convJet_sub_regConvJet_bound hα hα2 (spEps_pos n) hC0 hc
              hΦc_p (fun y => hd p.1 y) p.2
        _ < ε := hn
    have hregc : ∀ n : ℕ, Continuous (fun p : ι × Pos =>
        regConvJet α (spEps n) j (fun y => iteratedFDeriv ℝ j (ρ p.1) y) p.2) :=
      fun n => continuous_regConvJet_family (α := α) (R := spEps n) (j := j)
        (Φ := fun i y => iteratedFDeriv ℝ j (ρ i) y) hα (spEps_pos n) hC0 hc hΦjoint hd
    exact hunif.continuous (Filter.Eventually.of_forall hregc).frequently
  have hcont_top : Continuous (fun p : ι × Pos =>
      iteratedFDeriv ℝ (m + 1) (spConv α (ρ p.1)) p.2) := by
    obtain ⟨C, c, hC0, hc, hd⟩ := hdec m le_rfl
    have hΦjoint : Continuous (fun p : ι × Pos => iteratedFDeriv ℝ m (ρ p.1) p.2) :=
      hjoint m le_rfl
    have hfun : (fun p : ι × Pos => iteratedFDeriv ℝ (m + 1) (spConv α (ρ p.1)) p.2) =
        fun p : ι × Pos => dConvJetML α m (fun y => iteratedFDeriv ℝ m (ρ p.1) y) p.2 := by
      funext p
      have hEq := spConv_iteratedFDeriv_succ hα hα2 (m := m) (ρ := ρ p.1) (hcd p.1)
        (fun k hk => by
          obtain ⟨Ck, ck, hCk0, hck, hdk⟩ := hdec k hk
          exact ⟨Ck, ck, hCk0, hck, fun y => hdk p.1 y⟩)
      exact congrFun hEq p.2
    rw [hfun]
    let C0 : ℝ := spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)
    have hC00 : 0 ≤ C0 := by
      have h1 := (spRkFarDerivC_spec α hα).1
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (α + 1) := Real.rpow_nonneg (by norm_num) _
      simp only [C0]; nlinarith [hα]
    have hden : 0 < 2 - α := by linarith
    have hpow := spEps_rpow_tendsto_zero (p := 2 - α) hden
    have hconst : Tendsto (fun n : ℕ =>
        (C * C0 * (4 * Real.pi / (2 - α))) * (3 * spEps n) ^ (2 - α))
        atTop (𝓝 ((C * C0 * (4 * Real.pi / (2 - α))) * 0)) := hpow.const_mul _
    have htend : Tendsto (fun n : ℕ =>
        C * C0 * (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α))) atTop (𝓝 0) := by
      have h0 : (C * C0 * (4 * Real.pi / (2 - α))) * 0 = 0 := mul_zero _
      rw [h0] at hconst
      refine hconst.congr fun n => ?_
      ring
    have hunif : TendstoUniformly (fun n : ℕ => fun p : ι × Pos =>
        regDConvJetML α (spEps n) m (fun y => iteratedFDeriv ℝ m (ρ p.1) y) p.2)
        (fun p : ι × Pos =>
          dConvJetML α m (fun y => iteratedFDeriv ℝ m (ρ p.1) y) p.2) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hev := (Metric.tendsto_nhds.mp htend) ε hε
      filter_upwards [hev] with n hn
      intro p
      have hΦc_p : Continuous (fun y : Pos => iteratedFDeriv ℝ m (ρ p.1) y) := by
        have h := (hjoint m le_rfl).comp (f := fun y : Pos => (p.1, y))
          (continuous_const.prodMk continuous_id)
        simpa [Function.comp_def] using h
      have hb0 : 0 ≤ C * C0 * (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α)) := by
        have hbase : 0 ≤ 3 * spEps n := mul_nonneg (by norm_num) (spEps_pos n).le
        have hr : 0 ≤ (3 * spEps n) ^ (2 - α) := Real.rpow_nonneg hbase _
        have hpi : 0 ≤ Real.pi := Real.pi_pos.le
        positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
      rw [dist_eq_norm]
      calc ‖dConvJetML α m (fun y => iteratedFDeriv ℝ m (ρ p.1) y) p.2 -
            regDConvJetML α (spEps n) m (fun y => iteratedFDeriv ℝ m (ρ p.1) y) p.2‖
          ≤ C * C0 * (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α)) := by
            have h := dConvJetML_sub_regDConvJetML_bound (α := α) (R := spEps n)
              (C := C) (c := c) hα hα2 (spEps_pos n) hC0 hc
              hΦc_p (fun y => hd p.1 y) p.2
            simpa [C0] using h
        _ < ε := hn
    have hregc : ∀ n : ℕ, Continuous (fun p : ι × Pos =>
        regDConvJetML α (spEps n) m (fun y => iteratedFDeriv ℝ m (ρ p.1) y) p.2) :=
      fun n => continuous_regDConvJetML_family (α := α) (R := spEps n) (j := m)
        (Φ := fun i y => iteratedFDeriv ℝ m (ρ i) y) hα (spEps_pos n) hC0 hc hΦjoint hd
    exact hunif.continuous (Filter.Eventually.of_forall hregc).frequently
  have hcont_all : ∀ j ≤ m + 1, Continuous (fun p : ι × Pos =>
      iteratedFDeriv ℝ j (spConv α (ρ p.1)) p.2) := by
    intro j hj
    rcases Nat.lt_or_ge j (m + 1) with hjlt | hjge
    · exact hcont_conv j (Nat.lt_succ_iff.mp hjlt)
    · have hjeq : j = m + 1 := le_antisymm hj hjge
      subst hjeq
      exact hcont_top
  have hbound_mid : ∃ K : ℝ, 0 ≤ K ∧ ∀ j ≤ m, ∀ (i : ι) (x : Pos),
      ‖iteratedFDeriv ℝ j (spConv α (ρ i)) x‖ ≤ K := by
    have hex : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ (j ≤ m → ∀ (i : ι) (x : Pos),
        ‖iteratedFDeriv ℝ j (spConv α (ρ i)) x‖ ≤ B) := by
      intro j
      by_cases hj : j ≤ m
      · obtain ⟨C, c, hC0, hc, hd⟩ := hdec j hj
        let Bv : ℝ := C * (spConvPowC α c hα hα2 hc +
          ∫ y : Pos, Real.exp (-(c * ‖y‖)))
        have hBv0 : 0 ≤ Bv := by
          have hpow0 : 0 ≤ spConvPowC α c hα hα2 hc := (spConvPowC_spec α c hα hα2 hc).1
          have hint0 : 0 ≤ ∫ y : Pos, Real.exp (-(c * ‖y‖)) :=
            integral_nonneg fun y => (Real.exp_pos _).le
          exact mul_nonneg hC0 (add_nonneg hpow0 hint0)
        refine ⟨Bv, hBv0, fun _ i x => ?_⟩
        have hEq := spConv_iteratedFDeriv hα hα2 (m := j) (ρ := ρ i)
          ((hcd i).of_le (by exact_mod_cast hj))
          (fun k hk => by
            obtain ⟨Ck, ck, hCk0, hck, hdk⟩ := hdec k (le_trans hk hj)
            exact ⟨Ck, ck, hCk0, hck, fun y => hdk i y⟩)
        have hform : iteratedFDeriv ℝ j (spConv α (ρ i)) x =
            convJet α j (fun y => iteratedFDeriv ℝ j (ρ i) y) x := congrFun (hEq.1 j le_rfl) x
        rw [hform]
        exact norm_convJet_le hα hα2 hC0 hc
          (continuous_iteratedFDeriv_of_contDiff (hcd i) hj) (fun y => hd i y) x
      · exact ⟨0, le_rfl, fun h => absurd h hj⟩
    let b : ℕ → ℝ := fun j => Classical.choose (hex j)
    have hb0 : ∀ j, 0 ≤ b j := fun j => (Classical.choose_spec (hex j)).1
    have hb : ∀ j, j ≤ m → ∀ (i : ι) (x : Pos),
        ‖iteratedFDeriv ℝ j (spConv α (ρ i)) x‖ ≤ b j :=
      fun j => (Classical.choose_spec (hex j)).2
    let K : ℝ := Finset.sum (Finset.range (m + 1)) (fun j => b j)
    have hK0 : 0 ≤ K := Finset.sum_nonneg (s := Finset.range (m + 1)) (f := b)
      (fun j _ => hb0 j)
    refine ⟨K, hK0, fun j hj i x => ?_⟩
    refine (hb j hj i x).trans ?_
    exact Finset.single_le_sum (s := Finset.range (m + 1)) (a := j)
      (fun k _ => hb0 k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨Kmid, hKmid0, hKmid⟩ := hbound_mid
  -- top order bound
  obtain ⟨C, c, hC0, hc, hd⟩ := hdec m le_rfl
  let Btop : ℝ := C * (2 + α) * (spConvPowC α c hα hα2 hc)
  have hBtop0 : 0 ≤ Btop := by
    have hpow0 : 0 ≤ spConvPowC α c hα hα2 hc := (spConvPowC_spec α c hα hα2 hc).1
    have : 0 ≤ (2 : ℝ) + α := by linarith
    exact mul_nonneg (mul_nonneg hC0 this) hpow0
  have hKtop : ∀ (i : ι) (x : Pos),
      ‖iteratedFDeriv ℝ (m + 1) (spConv α (ρ i)) x‖ ≤ Btop := by
    intro i x
    have hEq := spConv_iteratedFDeriv_succ hα hα2 (m := m) (ρ := ρ i) (hcd i)
      (fun k hk => by
        obtain ⟨Ck, ck, hCk0, hck, hdk⟩ := hdec k hk
        exact ⟨Ck, ck, hCk0, hck, fun y => hdk i y⟩)
    have hform : iteratedFDeriv ℝ (m + 1) (spConv α (ρ i)) x =
        dConvJetML α m (fun y => iteratedFDeriv ℝ m (ρ i) y) x :=
      congrFun hEq x
    rw [hform]
    exact norm_dConvJetML_le hα hα2 hC0 hc
      (continuous_iteratedFDeriv_of_contDiff (hcd i) (le_refl m)) (fun y => hd i y) x
  refine ⟨hcd_succ, ?_, hcont_all⟩
  refine ⟨max Kmid Btop, le_trans hKmid0 (le_max_left _ _), fun j hj i x => ?_⟩
  rcases Nat.lt_or_ge j (m + 1) with hjlt | hjge
  · exact (hKmid j (Nat.lt_succ_iff.mp hjlt) i x).trans (le_max_left _ _)
  · have hjeq : j = m + 1 := le_antisymm hj hjge
    subst hjeq
    exact (hKtop i x).trans (le_max_right _ _)



end RieszChaos.I1
