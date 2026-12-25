module
public import ChaosF.Section6.Proofs.CoarseFirstRows
public import ChaosF.Section6.Proofs.CoarseEncounter
public import ChaosF.Section7.Proofs.ArrProbeSets
public import ChaosF.Section7.Proofs.PthPropTime
public import ChaosF.Section4.Proofs.FarBMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def matrixCoarseWeight (F : Pred) (N : ℕ) (s Cf : ℝ) (z w : Phase) : ℝ :=
  if coarseEncounter F N s (20*scRf N) (logScale N^2) Cf z w then 1 else 0

/-- The slow coarse envelope of a fine tuple has the usual conditional
mean. The speed cap on the fine endpoint is preserved under the shift. -/
theorem matrix_coarse_weight_facts {F : Pred} {N : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hpad : scTau N≤pad/2) {μ : Measure Phase} [IsProbabilityMeasure μ]
    (hμ : μ=RepulsiveChaos.markLaw F.E.f s) :
    Measurable (Function.uncurry (matrixCoarseWeight F N s Cf)) ∧
    (∀ z w,0≤matrixCoarseWeight F N s Cf z w) ∧
    ∀ z,∫⁻ w,ENNReal.ofReal (matrixCoarseWeight F N s Cf z w) ∂μ≤
      ENNReal.ofReal ((16*coarseMassK Cf cf*(8000+400*(1+Cf)))*scTau N*scRf N^2*logScale N^2) := by
  have hm := coarseEncounter_meas s (20*scRf N) (logScale N^2) P Bs T pad Cf cf h hpad
  refine ⟨Measurable.ite hm measurable_const measurable_const,fun z w=>by unfold matrixCoarseWeight; split_ifs <;> norm_num,?_⟩
  intro z
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hn₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by have := h.two; omega)
  obtain ⟨hR,_,hτ,hτ1,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N h.two
  have hCf := h.env.data.C_pos.le
  have hRτ : scRf N≤scTau N := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hL2 : 1≤logScale N^2 := one_le_pow₀ hL
  let A := {w : Phase | coarseEncounter F N s (20*scRf N) (logScale N^2) Cf z w}
  have hA : MeasurableSet A := (measurable_const.prodMk measurable_id) hm
  have he : (fun w=>ENNReal.ofReal (matrixCoarseWeight F N s Cf z w))=A.indicator (fun _=>1) := by
    funext w
    by_cases hw : w∈A <;> simp [matrixCoarseWeight,A] at hw ⊢ <;> simp [hw]
  rw [he]
  change (∫⁻ w,A.indicator (1 : Phase→ℝ≥0∞) w ∂μ)≤_
  rw [lintegral_indicator_one hA]
  have H := coarseEncounter_prob s (20*scRf N) (logScale N^2) P Bs T pad Cf cf h hpad (by positivity) (by positivity)
    μ 1 zero_le_one (by rw [hμ,ENNReal.ofReal_one,one_smul]) z
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : scRf N≤scTau N*logScale N^2 := hRτ.trans (by simpa using mul_le_mul_of_nonneg_left hL2 hτ.le)
  have h2 : logScale N^2+Cf*scTau N≤(1+Cf)*logScale N^2 := by nlinarith [mul_le_mul_of_nonneg_left (hτ1.trans hL2) hCf]
  calc
    _ = 16*coarseMassK Cf cf*(8000*scRf N^2*scRf N+400*scTau N*scRf N^2*(logScale N^2+Cf*scTau N)) := by ring
    _ ≤ 16*coarseMassK Cf cf*(8000*scRf N^2*(scTau N*logScale N^2)+400*scTau N*scRf N^2*((1+Cf)*logScale N^2)) := by
      gcongr; exact mul_nonneg (by norm_num) (coarseMassK_nonneg Cf cf hCf)
    _ = _ := by ring

theorem matrix_coarse_weight_dom {F : Pred} {N d : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hpad : scTau N≤pad/2) (b t : ℝ) (w : Fin (d+2)→Phase)
    (hw : w∈arr_probe_coarse N F s b t (fun _=>True))
    (hz : ‖(w 0).2‖≤logScale N^2) (hz' : ‖(w 1).2‖≤logScale N^2) :
    matrixCoarseWeight F N s Cf (w 0) (w 1)=1 := by
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hN _
  have hL := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,u,hu,_,_,hpos⟩ := hw
  have hhor : u∈F.hor N := ⟨hu.1,by linarith [hu.2,h.ok.length]⟩
  have H := coarseEncounter_of_visit s (20*scRf N) (logScale N^2) P Bs T pad Cf cf h hpad
    (by positivity) (by positivity) (w 0) (w 1) hz hz' ⟨u,hhor,hpos⟩
  simp [matrixCoarseWeight,H]

noncomputable def matrixTheta (F : Pred) (N : ℕ) (s : ℝ) (z w : Phase) : ℝ :=
  min 1 (coarseB F N s z w)

theorem matrix_theta_facts {F : Pred} {N : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hpad : scTau N≤pad/2) {μ : Measure Phase} [IsProbabilityMeasure μ]
    (hμ : μ=RepulsiveChaos.markLaw F.E.f s) :
    Measurable (Function.uncurry (matrixTheta F N s)) ∧
    (∀ z w,0≤matrixTheta F N s z w) ∧
    ∀ z,∫⁻ w,ENNReal.ofReal (matrixTheta F N s z w) ∂μ≤
      ENNReal.ofReal ((32*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) := by
  have hm := (coarseBC_meas s P Bs T pad Cf cf h hpad).1
  refine ⟨measurable_const.min hm,?_,?_⟩
  · intro z w
    have hR : 0≤scRf N := Real.rpow_nonneg (Nat.cast_nonneg N) _
    unfold matrixTheta coarseB
    exact le_min zero_le_one (mul_nonneg (mul_nonneg (by unfold charge; positivity) (by unfold scTau powScale; positivity))
      (integral_nonneg fun _=>by positivity))
  · intro z
    refine (lintegral_mono fun w=>ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
    have H := coarseB_mean s P Bs T pad Cf cf h hpad μ 1 zero_le_one (by rw [hμ,ENNReal.ofReal_one,one_smul]) z
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨_,_,hτ,_,_,_,_,_,_,_,_,hL,hlog⟩ := coarse_scale_bounds N h.two
    have hM := coarseMassK_nonneg Cf cf h.env.data.C_pos.le
    have hq : 0≤charge N := by unfold charge; positivity
    have hB : 8*1*coarseMassK Cf cf*(Real.logb 2 (1/scRf N)+2)+1≤(32*coarseMassK Cf cf+1)*logScale N := by
      nlinarith [mul_le_mul_of_nonneg_left hlog hM,mul_le_mul_of_nonneg_left hL hM]
    exact (mul_le_mul_of_nonneg_left hB (mul_nonneg hq (sq_nonneg _))).trans_eq (by ring)

theorem matrix_theta_eq {F : Pred} {N : ℕ} (L : Restart N) (back : Bool) (Z : Config N) (i k : Fin N) :
    Tw F L back Z (Icc F.α F.θ) i k=matrixTheta F N (L.I.from' back) (Z i) (Z k) := rfl

end ChaosF.Proofs
