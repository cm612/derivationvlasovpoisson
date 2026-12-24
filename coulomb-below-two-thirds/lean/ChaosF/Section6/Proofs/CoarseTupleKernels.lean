module
public import ChaosF.Section6.Proofs.CoarseEncounterGraph
public import ChaosF.Section6.Proofs.CoarseRowMomentBounds

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarseJ_cap {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hA : 0 < A) (z z' : Phase) :
    coarseJ F N s A z z' ≤ 8*A*jStar N := by
  let i : Fin N := ⟨0,by have := h.two; omega⟩
  let j : Fin N := ⟨1,by have := h.two; omega⟩
  have hij : j ≠ i := by intro hh; have := congrArg Fin.val hh; contradiction
  let Z : Config N := fun l => if l=i then z else z'
  have hi : Z i = z := if_pos rfl
  have hj : Z j = z' := if_neg hij
  have hc := coarse_Jw_cap s Z P Bs T pad Cf cf A h hpad hsmall hA i j
  rw [coarseJ_eq,hi,hj] at hc
  exact hc

noncomputable def coarseBcap (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) :=
  min 1 (coarseB F N s z z')

noncomputable def coarseSlow (F : Pred) (N : ℕ) (s A Cf : ℝ) (z z' : Phase) : ℝ :=
  if coarseEncounter F N s ((A+1)*scRf N) (logScale N^2) Cf z z' then 1 else 0

theorem coarseBcap_mean {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (coarseBcap F N s z z') ∂μ ≤ ENNReal.ofReal ((32*K*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) := by
  refine (lintegral_mono (fun z' => ENNReal.ofReal_le_ofReal (min_le_right _ _))).trans ?_
  exact (coarse_row_moment_bounds s P Bs T pad Cf cf h hpad hsmall hscale μ K hK hμ z).1

theorem coarseSlow_mean {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (hA : 0 ≤ A)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (coarseSlow F N s A Cf z z') ∂μ ≤
      ENNReal.ofReal (16*K*coarseMassK Cf cf*((A+1)^3+(A+1)^2*(1+Cf))*scTau N*scRf N^2*logScale N^2) := by
  let R := scRf N
  let τ := scTau N
  let L := logScale N
  let M := K*coarseMassK Cf cf
  have hM : 0 ≤ M := mul_nonneg hK (coarseMassK_nonneg Cf cf h.env.data.C_pos.le)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N from le_trans (by decide : 1≤2) h.two)
  obtain ⟨hR,_,hτ,hτ1,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N h.two
  have hRτ : R ≤ τ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hL2 : 1 ≤ L^2 := by change 1 ≤ logScale N^2; nlinarith
  have hCf := h.env.data.C_pos.le
  let E := {z' | coarseEncounter F N s ((A+1)*R) (L^2) Cf z z'}
  have hEm := coarseEncounter_meas s ((A+1)*R) (L^2) P Bs T pad Cf cf h hpad
  have hmap : Measurable (fun z' : Phase => (z,z')) := measurable_const.prodMk measurable_id
  have hE : MeasurableSet E := hmap hEm
  have he : (fun z' => ENNReal.ofReal (coarseSlow F N s A Cf z z')) = E.indicator (1 : Phase → ℝ≥0∞) := by
    funext z'
    by_cases hz : z' ∈ E
    · rw [indicator_of_mem hz]
      have hh : coarseEncounter F N s ((A+1)*scRf N) (logScale N^2) Cf z z' := hz
      simp [coarseSlow,hh]
    · rw [indicator_of_notMem hz]
      have hh : ¬coarseEncounter F N s ((A+1)*scRf N) (logScale N^2) Cf z z' := hz
      simp [coarseSlow,hh]
  rw [he,lintegral_indicator_one hE]
  have hh := coarseEncounter_prob s ((A+1)*R) (L^2) P Bs T pad Cf cf h hpad (by positivity) (by positivity) μ K hK hμ z
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  change 16*K*coarseMassK Cf cf*(((A+1)*R)^3+τ*((A+1)*R)^2*(L^2+Cf*τ)) ≤ _
  have h1 : R ≤ τ*L^2 := hRτ.trans (by simpa using mul_le_mul_of_nonneg_left hL2 hτ.le)
  have h2 : L^2+Cf*τ ≤ (1+Cf)*L^2 := by
    calc
      _ ≤ L^2+Cf*L^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hτ1.trans hL2) hCf)
      _ = _ := by ring
  calc
    _ = 16*M*((A+1)^3*R^2*R+τ*((A+1)*R)^2*(L^2+Cf*τ)) := by unfold M; ring
    _ ≤ 16*M*((A+1)^3*R^2*(τ*L^2)+τ*((A+1)*R)^2*((1+Cf)*L^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
    _ = _ := by unfold R τ L M; ring
end ChaosF.Proofs
