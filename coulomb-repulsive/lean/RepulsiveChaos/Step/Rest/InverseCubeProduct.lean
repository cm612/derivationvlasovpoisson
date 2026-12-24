module
public import RepulsiveChaos.Step.Rest.InverseCubeMoment

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Pointwise omission test using the bounded kernel, with the normalizations
of P2. Unlike a per-centre count, this is a common omitted SOURCE list. -/
def InverseCubeGood {N : ℕ} (δ d C : ℝ) (K : ℕ) (Z : Config N) : Prop :=
  ∃ R : Finset (Fin N), (R.card:ℝ) ≤ C*likelihoodScale δ N*logScale N^K ∧
    ∀ i : Fin N, (∑ j∈Finset.univ.filter (fun j => j≠i ∧ j∉R),inverseCubeKernel d (Z i) (Z j)) ≤ C*logScale N^K

theorem inverseCubeGood_measurable {N : ℕ} (δ d C : ℝ) (K : ℕ) :
    MeasurableSet {Z : Config N | InverseCubeGood δ d C K Z} := by
  unfold InverseCubeGood
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro R
  by_cases hc : (R.card:ℝ)≤C*likelihoodScale δ N*logScale N^K
  · have he : {Z : Config N | (R.card:ℝ)≤C*likelihoodScale δ N*logScale N^K ∧
       ∀ i : Fin N, (∑ j∈Finset.univ.filter (fun j => j≠i ∧ j∉R),inverseCubeKernel d (Z i) (Z j))≤C*logScale N^K} =
       ⋂ i : Fin N, {Z | (∑ j∈Finset.univ.filter (fun j => j≠i ∧ j∉R),inverseCubeKernel d (Z i) (Z j))≤C*logScale N^K} := by
      ext Z; simp [hc]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_sum
    intro j _
    change Measurable (fun Z : Config N => inverseCubeKernel d (Z i) (Z j))
    unfold inverseCubeKernel
    have hi : Measurable (fun Z : Config N => (Z i).1) := measurable_fst.comp (measurable_pi_apply i)
    have hj : Measurable (fun Z : Config N => (Z j).1) := measurable_fst.comp (measurable_pi_apply j)
    exact measurable_const.div ((measurable_const.max (hi.sub hj).norm).pow_const _)
  · simp [hc]

/-- Product-law source omission at arbitrary reference time. -/
theorem inverse_cube_product_test (δ T pad Cd cd c₀ conf : ℝ) (hδ : 0<δ) (hδ' : δ≤1/100)
    (hc₀ : 0<c₀) (hc₀' : c₀≤1) (hconf : 0<conf) :
    ∃ C : ℝ, 0<C ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cd cd f →
      ∀ N : ℕ, N₀≤N → 2≤N → ∀ t∈Icc 0 T,
      productLaw f t N {Z | ¬InverseCubeGood δ (c₀*spacingD N) C K Z} ≤
        ENNReal.ofReal (Real.exp (-conf*likelihoodScale δ N)) := by
  let θ := 1/6-δ/8
  have hθ : 0<θ := by dsimp [θ]; linarith
  let B := 1+320*max (rhoBound Cd cd) 0*ballVol
  have hB : 0<B := by dsimp [B]; have := ballVol_nonneg; positivity
  obtain ⟨C,hC,K,N₁,hP⟩ := omit_rows (α:=Phase) θ conf B 1 hθ hconf hB
  obtain ⟨N₂,hN₂⟩ := exists_nat_ge (1/c₀)
  refine ⟨C,hC,K,max N₁ N₂,?_⟩
  intro f hf N hN hN2 t ht
  let d := c₀*spacingD N
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hL := step_logScale_one_le hN2
  have hd : 0<d := by unfold d; exact mul_pos hc₀ (spacingD_pos (by omega))
  have hD : 0<spacingD N := spacingD_pos (by omega)
  have hND : (N:ℝ)*(spacingD N)^3=1 := by
    unfold spacingD
    rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hn.ne']
  have hNc : (N:ℝ)*d^3≤1 := by
    unfold d
    rw [mul_pow,← mul_left_comm,hND,mul_one]
    exact pow_le_one₀ hc₀.le hc₀'
  obtain ⟨J,hJ,hJL⟩ := dyadic_count_for_N N hN2
  have hdlarge : 1≤(N:ℝ)^2*d := by
    have hcn : 1≤(N:ℝ)*c₀ := by
      have hh : (N₂:ℝ)≤N := by exact_mod_cast (le_max_right _ _).trans hN
      exact (by simpa [mul_comm] using (div_le_iff₀ hc₀).mp (hN₂.trans hh))
    have hND' : 1≤(N:ℝ)*spacingD N := by
      unfold spacingD
      nth_rw 1 [← Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hn]
      exact Real.one_le_rpow hN1 (by norm_num)
    unfold d
    nlinarith [mul_le_mul hcn hND' (by norm_num) (by positivity : 0≤(N:ℝ)*c₀)]
  have hJd := hdlarge.trans (mul_le_mul_of_nonneg_right hJ.le hd.le)
  have hb (z : Phase) : (N:ℝ)*(∫ z',inverseCubeKernel d z z' ∂phaseLaw f t)≤B*logScale N^1 := by
    have hh := inverseCubeKernel_mean hf t ht d hd J hJd z
    have hr : 0≤rhoBound Cd cd := rhoBound_nonneg hf.C_pos.le
    have hv := ballVol_nonneg
    have hcoeff : 0≤1+64*(J:ℝ)*rhoBound Cd cd*ballVol := by positivity
    calc
      _ ≤ (N:ℝ)*(d^3+64*(J:ℝ)*rhoBound Cd cd*ballVol*d^3) := mul_le_mul_of_nonneg_left hh hn.le
      _ ≤ 1+64*(J:ℝ)*rhoBound Cd cd*ballVol := by
        have h := mul_le_mul_of_nonneg_right hNc hcoeff
        nlinarith
      _ ≤ _ := by
        unfold B
        rw [max_eq_left hr,pow_one]
        nlinarith [mul_le_mul_of_nonneg_right hJL (show 0≤64*rhoBound Cd cd*ballVol by positivity)]
  haveI := phaseLaw_isProb hf (stop_padded hf ht)
  obtain ⟨R,hRm,G,hGm,hGp,hG⟩ := hP N ((le_max_left _ _).trans hN) hN2 (phaseLaw f t)
    (inverseCubeKernel d) (inverseCubeKernel_measurable d) (inverseCubeKernel_mem d hd) hb
  have hsub : {Z : Config N | ¬InverseCubeGood δ d C K Z}⊆Gᶜ := by
    intro Z hZ hZG
    exact hZ ⟨R Z,(hG Z hZG).1,(hG Z hZG).2⟩
  exact (measure_mono hsub).trans hGp

end RepulsiveChaos.StepRest
