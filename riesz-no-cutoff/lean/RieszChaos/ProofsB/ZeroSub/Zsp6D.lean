module

public import RieszChaos.ProofsB.ZeroSub.Zsp6C
public import RieszChaos.ProofsB.ZeroSub.ZspDefs

/-! # zsp_6, part D: integrability of the pair slices `P(Φ·, Φx') · ℓ(·, x)` against the
physical measure, for the linearised and the regularised linearised kernel. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The spatial density of an integrable function is integrable. -/
theorem zsp6_density_integrable {g : ℝ → Phase → ℝ} {t : ℝ} (hint : Integrable (g t)) :
    Integrable (spatialDensity g t) := by
  unfold spatialDensity
  exact (show Integrable (fun p : Pos × Pos => g t p) (volume.prod volume) from hint).integral_prod_left

/-- Generic integrability of `P(Φ_{0,s}·, Φ_{0,s}x') · Lin(·, x)` under the density `F N s`. -/
theorem zsp6_int_gen (hα0 : 0 < α) (hα3 : α < 3) (D : LinearisedData α T f)
    (hb : ZspBasic D F) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (hgm : Measurable (F N s)) (hgnn : ∀ z, 0 ≤ F N s z) (hΦm : Measurable (D.Φ 0 s))
    {P0 : Phase → Phase → ℝ} (hP0m : Measurable (fun p : Phase × Phase => P0 p.1 p.2))
    (x x' : Phase) {C0 Cs Ce : ℝ} (hC0 : 0 ≤ C0) (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hPz : ∀ v, |P0 (D.Φ 0 s v) (D.Φ 0 s x')| ≤ C0 * F N 0 (D.Φ 0 s v) ^ (-(2 * (1/16 : ℝ))))
    {Lin : Phase → Phase → ℝ} (hLm : Measurable (fun p : Phase × Phase => Lin p.1 p.2))
    (hLb : ∀ u z', ‖Lin u z'‖ ≤ Cs * F N s u ^ (-(1/16 : ℝ)) *
      (‖rieszKernel α (position u - position z')‖ + Ce)) :
    Integrable (fun v => P0 (D.Φ 0 s v) (D.Φ 0 s x') * Lin v x) (vlasovMeasure (F N) s) := by
  have hp0 : (0 : ℝ) < 2 * (1/16 : ℝ) + 1/16 := by norm_num
  have hp1 : 2 * (1/16 : ℝ) + 1/16 < 1 := by norm_num
  obtain ⟨c, hc, hw⟩ := hb.weight (2 * (1/16 : ℝ) + 1/16) hp0.le hp1
  have hw1 : ∫⁻ w, ENNReal.ofReal (F N s w ^ (-(2 * (1/16 : ℝ) + 1/16))) ∂(vlasovMeasure (F N) s) < ⊤ :=
    lt_of_le_of_lt (hw N hN s hs).1 hc
  have hwK : ∀ y : Pos, ∫⁻ w, ENNReal.ofReal (F N s w ^ (-(2 * (1/16 : ℝ) + 1/16))) *
      ENNReal.ofReal ‖rieszKernel α (y - w.1)‖ ∂(vlasovMeasure (F N) s) < ⊤ := by
    intro y
    have hg' : Measurable (fun z : Pos => ENNReal.ofReal ‖rieszKernel α z‖) :=
      ENNReal.measurable_ofReal.comp (pr_rieszKernel_measurable α).norm
    exact lt_of_le_of_lt ((hw N hN s hs).2 _ hg' y)
      (ENNReal.mul_lt_top hc (zsp6_convol_lt_top hα0 hα3 y))
  have hlin : ∀ u : Phase, ‖Lin u x‖ ≤ Cs * F N s u ^ (-(1/16 : ℝ)) *
      (‖rieszKernel α (x.1 - u.1)‖ + Ce) := by
    intro u
    have h := hLb u x
    have e : ‖rieszKernel α (position u - position x)‖ = ‖rieszKernel α (position x - position u)‖ :=
      zsp6_norm_rieszKernel_sub_comm (position u) (position x)
    rw [e] at h
    exact h
  have hPzm : Measurable (fun v : Phase => P0 (D.Φ 0 s v) (D.Φ 0 s x')) :=
    hP0m.comp (hΦm.prodMk measurable_const)
  have hLm' : Measurable (fun u : Phase => Lin u x) :=
    hLm.comp (measurable_id.prodMk measurable_const)
  have hPz' : ∀ v, |P0 (D.Φ 0 s v) (D.Φ 0 s x')| ≤ C0 * F N s v ^ (-(2 * (1/16 : ℝ))) := by
    intro v
    rw [hb.density N hN s hs v]
    exact hPz v
  exact zsp6_integrable_pair (μ := vlasovMeasure (F N) s) (g := F N s) (l := 1/16) (lam := 1/16)
    (by norm_num) (by norm_num) hgm hgnn hw1 hwK
    (fun v => P0 (D.Φ 0 s v) (D.Φ 0 s x')) (fun u => Lin u x) hC0 hCs hCe hPzm hLm' hPz' x hlin

/-- The pointwise bound of the backward kernel at `l = 1/16` in the initial frame. -/
theorem zsp6_P_bound {D : LinearisedData α T f} {P : ZsbArray D F χ} (hP : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ Measurable (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2) ∧
      ∀ z w, |(P R hR N hN).P s t z w| ≤
        C * F N 0 z ^ (-(2 * (1/16 : ℝ))) * F N 0 w ^ (-(2 * (1/16 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := hP.2.1 R hR (1/16 : ℝ) (by norm_num) (by norm_num)
  have hb2 := hC N hN s hs t ht
  dsimp only at hb2
  refine ⟨C, hC0, ?_, ?_⟩
  · exact (hb2.1.continuous.measurable)
  · intro z w
    have h := (hb2.2.2 z w).2.2
    refine le_trans ?_ h
    refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
    exact le_add_of_nonneg_right (norm_nonneg _)

/-- Common data of the pair slices at level `N`: the score, field and density bounds. -/
theorem zsp6_int_zPh_lin {D : LinearisedData α T f} {P : ZsbArray D F χ} (hα0 : 0 < α)
    (hα3 : α < 3) (H : ZsbFamily α T f F (rieszField α f)) (hb : ZspBasic D F)
    (hP : ZsbRegular P) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (x x' : Phase) :
    Integrable (fun v => (P R hR N hN).P s t (D.Φ 0 s v) (D.Φ 0 s x') *
      linearisedKernel α (F N) s v x) (vlasovMeasure (F N) s) := by
  obtain ⟨C, hC0, hPm, hPb⟩ := zsp6_P_bound hP hR hN hs ht
  obtain ⟨M, _, hM⟩ := hb.deriv
  have hΦm : Measurable (D.Φ 0 s) := ((hM s hs).1.continuous).measurable
  obtain ⟨Cs, hCs0, hsc⟩ := H.score (1/16 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨Ce, hCe0, hEb⟩ := H.field
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [H.hT]⟩
  have hg0 : ∀ z, 0 ≤ F N s z := fun z => (H.prob N s hs).1 z
  have hgnn0 : ∀ z, 0 ≤ F N 0 z := fun z => (H.prob N 0 h0).1 z
  have hgm : Measurable (F N s) := H.meas N s hs
  have hC0' : 0 ≤ C * F N 0 (D.Φ 0 s x') ^ (-(2 * (1/16 : ℝ))) :=
    mul_nonneg hC0 (Real.rpow_nonneg (hgnn0 _) _)
  have hPz : ∀ v, |(P R hR N hN).P s t (D.Φ 0 s v) (D.Φ 0 s x')| ≤
      (C * F N 0 (D.Φ 0 s x') ^ (-(2 * (1/16 : ℝ)))) * F N 0 (D.Φ 0 s v) ^ (-(2 * (1/16 : ℝ))) := by
    intro v
    exact (hPb (D.Φ 0 s v) (D.Φ 0 s x')).trans_eq (by ring)
  have hLb : ∀ u z', ‖linearisedKernel α (F N) s u z'‖ ≤ Cs * F N s u ^ (-(1/16 : ℝ)) *
      (‖rieszKernel α (position u - position z')‖ + Ce) := fun u z' =>
    zsp6_lin_norm_le ((hsc N hN s hs).1) (fun y => (hEb N hN s hs y).1) hCs0 hg0 u z'
  have hLm := zsp6_lin_meas (H.score_meas N hN s hs) (H.field_meas N hN s hs)
  exact zsp6_int_gen hα0 hα3 D hb hN hs hgm hg0 hΦm hPm x x' hC0' hCs0 hCe0 hPz hLm hLb

/-- Integrability of the regularised pair slice `P(Φ·, Φx') · regLin(·, x)`. -/
theorem zsp6_int_zPh_reg {D : LinearisedData α T f} {P : ZsbArray D F χ} (hα0 : 0 < α)
    (hα3 : α < 3) (hχ : SmoothCutoff χ) (H : ZsbFamily α T f F (rieszField α f))
    (hb : ZspBasic D F) (hP : ZsbRegular P) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (x x' : Phase) :
    Integrable (fun v => (P R hR N hN).P s t (D.Φ 0 s v) (D.Φ 0 s x') *
      regularisedLinearisedKernel α χ R (F N) s v x) (vlasovMeasure (F N) s) := by
  obtain ⟨C, hC0, hPm, hPb⟩ := zsp6_P_bound hP hR hN hs ht
  obtain ⟨M, _, hM⟩ := hb.deriv
  have hΦm : Measurable (D.Φ 0 s) := ((hM s hs).1.continuous).measurable
  obtain ⟨Cs, hCs0, hsc⟩ := H.score (1/16 : ℝ) (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [H.hT]⟩
  have hg0 : ∀ z, 0 ≤ F N s z := fun z => (H.prob N s hs).1 z
  have hgnn0 : ∀ z, 0 ≤ F N 0 z := fun z => (H.prob N 0 h0).1 z
  have hgm : Measurable (F N s) := H.meas N s hs
  have hC0' : 0 ≤ C * F N 0 (D.Φ 0 s x') ^ (-(2 * (1/16 : ℝ))) :=
    mul_nonneg hC0 (Real.rpow_nonneg (hgnn0 _) _)
  have hPz : ∀ v, |(P R hR N hN).P s t (D.Φ 0 s v) (D.Φ 0 s x')| ≤
      (C * F N 0 (D.Φ 0 s x') ^ (-(2 * (1/16 : ℝ)))) * F N 0 (D.Φ 0 s v) ^ (-(2 * (1/16 : ℝ))) := by
    intro v
    exact (hPb (D.Φ 0 s v) (D.Φ 0 s x')).trans_eq (by ring)
  -- the density and its bound
  have hρint : Integrable (spatialDensity (F N) s) :=
    zsp6_density_integrable (H.prob N s hs).2.1
  obtain ⟨A, hA0, hdA⟩ := H.decay 4
  have hI0 : (0 : ℝ) ≤ ∫ v : Pos, (1 + ‖v‖) ^ (-(4 : ℝ)) :=
    integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  have hρ0 : ∀ y, 0 ≤ spatialDensity (F N) s y := fun y => integral_nonneg fun v => hg0 (y, v)
  have hρM : ∀ y, spatialDensity (F N) s y ≤ A * ∫ v : Pos, (1 + ‖v‖) ^ (-(4 : ℝ)) :=
    fun y => zsp6_density_sup hg0 (hdA N hN s hs) y
  obtain ⟨Cr, hCr⟩ := zsp6_regField_bound hχ hR hα0 hα3 hρ0 hρint
    (mul_nonneg hA0 hI0) hρM
  have hCr0 : 0 ≤ Cr := (norm_nonneg _).trans (hCr 0)
  have hEr : ∀ y : Pos, ‖regularisedRieszField α χ R (F N) s y‖ ≤ Cr := fun y => hCr y
  have hLb : ∀ u z', ‖regularisedLinearisedKernel α χ R (F N) s u z'‖ ≤ Cs * F N s u ^ (-(1/16 : ℝ)) *
      (‖rieszKernel α (position u - position z')‖ + Cr) := fun u z' =>
    zsp6_reg_lin_norm_le hχ hR ((hsc N hN s hs).1) hEr hCs0 hg0 u z'
  have hLm := zsp6_reglin_meas (α := α) hχ hR (H.score_meas N hN s hs)
    (zsp6_density_meas (H.smooth N s hs).continuous)
  exact zsp6_int_gen hα0 hα3 D hb hN hs hgm hg0 hΦm hPm x x' hC0' hCs0 hCr0 hPz hLm hLb

end RieszChaos.ProofsB
