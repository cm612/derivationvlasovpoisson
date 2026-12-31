module

public import RieszChaos.ProofsB.Cut.AsmMovingSum

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- Sum the tapered pair terms with the original E6b normalization. -/
noncomputable def cut_asm_taper_sum (r : ScalesRow) {N : ℕ}
    (Q : Fin N → Fin N → ℝ → Config N → ℝ) (Z : Config N) :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
    ∫ u in (0:ℝ)..signH r N, (1-u/signH r N)*Q i j u Z

set_option maxHeartbeats 600000 in
/-- Exact integrated residual in terms of the averaged gated prediction,
transport, Newton switch, and reference-visit pieces. -/
theorem cut_asm_residual_pieces (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) :
    let h := signH D.row N
    let μ := productLaw (D.F N) s N
    let ν := volume.restrict (Ioc 0 h)
    let L := cutL D.χ D.row (cut_raw D n N) s
    let T := cut_asm_transport_jet D n s
    let S := cut_asm_switch_jet D n s
    let V := cut_asm_visit_jet D n s
    (∀ᵐ Z ∂μ, IsCollisionFree Z) →
    (∀ i j : Fin N, i < j →
      Integrable (Function.uncurry (L i j)) (ν.prod μ) ∧
      Integrable (Function.uncurry (T i j)) (ν.prod μ) ∧
      Integrable (Function.uncurry (S i j)) (ν.prod μ) ∧
      Integrable (Function.uncurry (V i j)) (ν.prod μ)) →
    ∀ᵐ Z ∂μ,
      particleTransportDerivative D.T (D.S N) (cut_primitive D n N) s Z +
        pairKernelAverage (cut_Q D N s) Z =
      cutA D.row (cutL D.χ D.row (cut_raw D n N)) s Z +
        cut_asm_taper_sum D.row T Z - cut_asm_taper_sum D.row S Z + cut_asm_taper_sum D.row V Z := by
  classical
  intro h μ ν L T S V hfree HI
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  have hh : 0 < h := signH_pos D.row hN
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hpair (i j : Fin N) (hij : i < j) : ∀ᵐ Z ∂μ,
      cut_moving_integral D n N s i j Z =
        (1/h)*(∫ u in (0:ℝ)..h, L i j u Z) +
        (∫ u in (0:ℝ)..h, (1-u/h)*T i j u Z) -
        (∫ u in (0:ℝ)..h, (1-u/h)*S i j u Z) +
        (∫ u in (0:ℝ)..h, (1-u/h)*V i j u Z) := by
    obtain ⟨hL,hT,hS,hV⟩ := HI i j hij
    filter_upwards [hL.swap.prod_right_ae,hT.swap.prod_right_ae,
      hS.swap.prod_right_ae,hV.swap.prod_right_ae] with Z hzL hzT hzS hzV
    let w (u : ℝ) := 1-u/h
    have hw : AEStronglyMeasurable w ν := (measurable_const.sub (measurable_id.div_const _)).aestronglyMeasurable
    have hw' : ∀ᵐ u ∂ν, ‖w u‖ ≤ (1:ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      obtain ⟨h₀,h₁⟩ := cut_asm_taper_bounds hh ⟨hu.1.le,hu.2⟩
      simpa only [w,Real.norm_eq_abs,abs_of_nonneg h₀] using h₁
    have I₀ : IntervalIntegrable (fun u => L i j u Z) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).2 hzL
    have I₁ : IntervalIntegrable (fun u => w u*T i j u Z) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).2 (hzT.bdd_mul hw hw')
    have I₂ : IntervalIntegrable (fun u => w u*S i j u Z) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).2 (hzS.bdd_mul hw hw')
    have I₃ : IntervalIntegrable (fun u => w u*V i j u Z) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).2 (hzV.bdd_mul hw hw')
    unfold cut_moving_integral
    calc
      _ = ∫ u in (0:ℝ)..h, ((1/h)*L i j u Z+w u*T i j u Z)-w u*S i j u Z+w u*V i j u Z := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hh.le] at hu
        dsimp only
        rw [cut_asm_moving_split D hf n hN ha s hs hij.ne u hu Z]
        unfold w
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (((I₀.const_mul _).add I₁).sub I₂) I₃,
          intervalIntegral.integral_sub ((I₀.const_mul _).add I₁) I₂,
          intervalIntegral.integral_add (I₀.const_mul _) I₁,intervalIntegral.integral_const_mul]
  have hall : ∀ᵐ Z ∂μ, ∀ i j : Fin N, i < j →
      cut_moving_integral D n N s i j Z =
        (1/h)*(∫ u in (0:ℝ)..h, L i j u Z) +
        (∫ u in (0:ℝ)..h, (1-u/h)*T i j u Z) -
        (∫ u in (0:ℝ)..h, (1-u/h)*S i j u Z) +
        (∫ u in (0:ℝ)..h, (1-u/h)*V i j u Z) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i < j
    · exact (hpair i j hij).mono (fun _ h _ => h)
    · exact ae_of_all _ fun _ hh => (hij hh).elim
  filter_upwards [hfree,hall] with Z hZ hJet
  rw [cut_moving_residual D hf n hN ha s hs' Z hZ]
  unfold cut_moving_total cut_asm_taper_sum cutA
  let J (i : Fin N) := Finset.univ.filter (i < ·)
  have hsum (i : Fin N) :
      (∑ j ∈ J i, cut_moving_integral D n N s i j Z) =
      ∑ j ∈ J i,
        ((1/h)*(∫ u in (0:ℝ)..h, L i j u Z) +
        (∫ u in (0:ℝ)..h, (1-u/h)*T i j u Z) -
        (∫ u in (0:ℝ)..h, (1-u/h)*S i j u Z) +
        (∫ u in (0:ℝ)..h, (1-u/h)*V i j u Z)) :=
    Finset.sum_congr rfl (fun j hj => hJet i j (Finset.mem_filter.mp hj).2)
  unfold J at hsum
  simp only [hsum,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [mul_inv]
  ring

end RieszChaos.ProofsB
