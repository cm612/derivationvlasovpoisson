module

public import RieszChaos.ProofsB.VariantSub.ClosedBoxScoreStability
public import RieszChaos.ProofsB.VariantSub.RelativeLogBounds

/-! # Uniform continuity of Fisher entries on a fixed closed parameter block -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology

set_option maxHeartbeats 800000 in
theorem variant_fixed_block_fisher_continuity {ell m : ℕ} {a C δ : ℝ}
    (ha : 0<a) (hC : 0≤C) (hδ : 0<δ) :
    ∃ ε : ℝ,0<ε ∧
      ∀ (f g : ParameterSpace ell→Phase→ℝ),
      paramLogDerivativeBound f a m C → paramLogDerivativeBound g a m C →
      (∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (f η)) →
      (∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (g η)) →
      fisherEntryIntegrable f a → fisherEntryIntegrable g a →
      (∀ η∈doubledParameterBox a ell,∀ z,|Real.log (f η z)-Real.log (g η z)| ≤ ε) →
      ∀ η∈doubledParameterBox a ell,∀ i j,|fisherMatrix f a η i j-fisherMatrix g a η i j| ≤ δ := by
  let B := C*(m:ℝ)^9
  let H := C*(m:ℝ)^18
  let J := 2*B
  let S := 4*(2*a)*(ell:ℝ)*H
  let r := min 1 (δ/(4*(1+J*S)))
  have hB : 0≤B := by dsimp [B]; positivity
  have hH : 0≤H := by dsimp [H]; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  have hS : 0≤S := by dsimp [S]; positivity
  have hr : 0<r := lt_min zero_lt_one (by positivity)
  have hr₁ : r≤1 := min_le_left _ _
  have hr' : J*S*r≤δ/4 := by
    have hh := (le_div_iff₀ (show 0<4*(1+J*S) by positivity)).mp (min_le_right (1:ℝ) (δ/(4*(1+J*S))))
    nlinarith
  let R (e : ℝ) := B^2*(Real.exp e-1)+J*(2*e/((2*a)*r))
  have hRc : Continuous R := (continuous_const.mul (Real.continuous_exp.sub continuous_const)).add
    (continuous_const.mul ((continuous_const.mul continuous_id).div_const _))
  have hR₀ : R 0=0 := by simp [R]
  have hRlim : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 (R 0)) :=
      (hRc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [hR₀] using ht
  have hE : ∀ᶠ e : ℝ in 𝓝[>] 0,0<e ∧ R e<δ/2 :=
    (eventually_mem_nhdsWithin : ∀ᶠ e : ℝ in 𝓝[>] 0,e∈Ioi 0).and (hRlim.eventually (eventually_lt_nhds (by positivity)))
  obtain ⟨ε,hε,hR⟩ := hE.exists
  refine ⟨ε,hε,?_⟩
  intro f g hf hg hPf hPg hIf hIg he η hη i j
  have Hscore (z : Phase) (k : Fin ell) :
      |fisherScore f a η z k-fisherScore g a η z k| ≤ 2*ε/((2*a)*r)+S*r := by
    have hh (w : ParameterSpace ell→Phase→ℝ) (hw : paramLogDerivativeBound w a m C)
        (x : ParameterSpace ell) (hx : x∈cube 0 (2*a)) (k l : Fin ell) :
        |hessCoord (cube 0 (2*a)) (fun ξ=>Real.log (w ξ z)) x k l| ≤ H := by
      have hmem : x∈doubledParameterBox a ell := by simpa only [doubled_box_eq_cube] using hx
      have hb := hw.2 2 (by omega) (by omega) (fun r=>if r=0 then k else l) x hmem z
      simpa only [paramPartialDeriv,doubled_box_eq_cube,hessCoord,H] using hb
    have H' := variant_closed_box_score_stability (show 0<2*a by positivity) hH
      (fun ξ=>Real.log (f ξ z)) (fun ξ=>Real.log (g ξ z))
      (by simpa only [doubled_box_eq_cube] using hf.1 z) (by simpa only [doubled_box_eq_cube] using hg.1 z)
      (hh f hf) (hh g hg) (by simpa only [doubled_box_eq_cube] using hη) k hr hr₁ hε.le
      (fun x hx=>he x (by simpa only [doubled_box_eq_cube] using hx) z)
    simpa only [fisherScore,doubled_box_eq_cube,scoreCoord,S] using H'
  have hI := variant_log_to_integral hε.le (hPf η hη) (hPg η hη) (he η hη)
  refine (variant_fisher_entry_stability hB (show 0≤2*ε/((2*a)*r)+S*r by positivity)
    f g hη (hPf η hη) (hPg η hη) hIf hIg
    (score_bound_on_box f a C m ha hf η hη) (score_bound_on_box g a C m ha hg η hη)
    (fun k z=>Hscore z k) i j).trans ?_
  have hb := mul_le_mul_of_nonneg_left hI (sq_nonneg B)
  dsimp only [R,J] at hR
  dsimp only [J] at hr'
  nlinarith only [hb,hR,hr',hδ]

end RieszChaos.ProofsB
