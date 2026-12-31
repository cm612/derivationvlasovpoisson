module

public import RieszChaos.ProofsB.Cut.CoulMixturePairNorm

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

set_option maxHeartbeats 720000 in
theorem cut_coul_mixture_outer_of_score (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hslice : cut_mix_centring_at D)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hScore : ∀ ε : ℝ, 0 < ε → ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ z, ‖D.a N s z‖ ≤ L*(N:ℝ)^ε) :
    cut_coul_mixture_outer_data D := by
  intro ε hε
  obtain ⟨C,E,hC,hE,H⟩ := cut_coul_mixture_pair_rows D hm
  obtain ⟨L,hL,HL⟩ := hScore ε hε
  let A := 2*E.toReal+2*C.toReal^2
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨2*L*Real.sqrt A*Real.sqrt 2,by positivity,?_⟩
  filter_upwards [HL,eventually_ge_atTop (1:ℕ)] with N HL hN
  intro s hs
  let f := D.F N
  let μ := vlasovMeasure f s
  let R := cut_coul_shell_top_at N
  let X := (N:ℝ)^ε
  let K := regularisedKernel 2 D.χ R
  let W := regularisedRieszField 2 D.χ R f s
  let J := regularisedLinearisedKernel 2 D.χ R f s
  let B := 2*(L*X)*Real.sqrt A*R^(-(1:ℝ)/2)
  have hX : 0 ≤ X := by unfold X; positivity
  obtain ⟨hR,hR₁,hRe⟩ := cut_coul_shell_outer_scale hN
  have hR' : 0 < R := hR
  have hB : 0 ≤ B := by unfold B; positivity
  have ht := profileTimeInterval_subset hs
  let _ := D.prob N hN s ht
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hf := D.meas N hN s ht
  obtain ⟨B₀,hB₀,hDens⟩ := cut_mix_density_bracket D hm 8
  have hnon (z : Phase) := (hDens N s ht z).1
  obtain ⟨_,_,_,hc⟩ := hslice N hN s hs
  have hψ : Measurable (velocityScore f s) := by
    rw [show velocityScore f s = D.a N s from congrFun (ha N).symm s]
    exact cut_mix_trial_score_meas D N hN ht
  have hψb (z : Phase) : ‖velocityScore f s z‖ ≤ L*X := by
    rw [show velocityScore f s = D.a N s from congrFun (ha N).symm s]
    exact HL s hs z
  have hKm : Measurable K := pr_regKernel_measurable (α := 2) D.hχ hR
  have hKb (y : Pos) : ‖K y‖ ≤ R^(-(2:ℝ)) := pr_regKernel_bound hα D.hχ hR y
  have hWm : Measurable W := cut_slice_kernel_measurable hf hKm
  have hKi (x : Pos) : Integrable (fun z : Phase => K (x-position z)) μ := by
    refine (integrable_const (R^(-(2:ℝ)))).mono'
      (hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun z => hKb _)
  have hWF (x : Pos) : (∫ w : Phase, K (x-position w) ∂μ) = W x :=
    cut_slice_kernel_fubini hf hnon (fun y => K (x-y)) (hKi x)
  have hWb (x : Pos) : ‖W x‖ ≤ C.toReal :=
    cut_coul_mix_field_bound hf hnon hC.ne (hKi x)
      ((lintegral_mono fun w => ENNReal.ofReal_le_ofReal (cut_coul_reg_le D.χ D.hχ hR _)).trans
        (H N hN s hs x).1)
  have hJ : Measurable (Function.uncurry J) := by
    have hk : Measurable (fun p : Phase × Phase => K (position p.1-position p.2)) :=
      hKm.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
    exact (hψ.comp measurable_fst).inner (hk.sub (hWm.comp (measurable_fst.comp measurable_fst)))
  have hcent : IsSeparatelyCentredKernel μ J := by
    constructor
    · intro z
      change (∫ w : Phase, ⟪velocityScore f s z,K (position z-position w)-W (position z)⟫_ℝ ∂μ) = 0
      have hi : Integrable (fun w : Phase => K (position z-position w)-W (position z)) μ :=
        (hKi (position z)).sub (integrable_const _)
      rw [integral_inner hi,integral_sub (hKi (position z)) (integrable_const _),
        hWF,integral_const,probReal_univ,one_smul,sub_self,inner_zero_right]
    · intro w
      let G := fun x => K (x-position w)-W x
      have hmG : Measurable G := (hKm.comp (measurable_id.sub_const _)).sub hWm
      refine hc hmG (pr_bounded_weight_integrable hmG (M := R^(-(2:ℝ))+C.toReal) fun x =>
        (norm_sub_le _ _).trans (add_le_add (hKb _) (hWb x)))
  have hJb (z w : Phase) : |J z w| ≤ (L*X)*(R^(-(2:ℝ))+C.toReal) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z)
      ((norm_sub_le _ _).trans (add_le_add (hKb _) (hWb _))) (norm_nonneg _) (mul_nonneg hL hX))
  have hRow (z : Phase) : (∫ w, J z w^2 ∂μ) ≤ B^2/4 := by
    let F := fun w : Phase => K (position z-position w)
    let G := fun w : Phase => ‖F w‖^2
    have hFm : Measurable F := hKm.comp (measurable_const.sub measurable_fst)
    have hGi : Integrable G μ := by
      refine (integrable_const ((R^(-(2:ℝ)))^2)).mono' (hFm.norm.pow_const _).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hKb _) _
    have hGa : (∫ w, G w ∂μ) ≤ E.toReal * R^(-1:ℝ) := by
      rw [Real.rpow_neg_one]
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      rw [ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun _ => sq_nonneg _),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hE.ne]
      exact (H N hN s hs (position z)).2 R hR hR₁
    let D₀ := 2*(L*X)^2
    have hcap (w : Phase) : J z w^2 ≤ D₀*(G w+‖W (position z)‖^2) := by
      have hh := (abs_real_inner_le_norm (velocityScore f s z) (F w-W (position z))).trans
        (mul_le_mul_of_nonneg_right (hψb z) (norm_nonneg _))
      have hJs := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs,mul_pow] at hJs
      refine hJs.trans ?_
      have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F w) (W (position z))) 2
      have he : ‖F w-W (position z)‖^2 ≤ 2*(G w+‖W (position z)‖^2) := by
        unfold G
        nlinarith [sq_nonneg (‖F w‖-‖W (position z)‖)]
      exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by unfold D₀; ring)
    have hi : Integrable (fun w => D₀*(G w+‖W (position z)‖^2)) μ :=
      (hGi.add (integrable_const _)).const_mul _
    have hJi : Integrable (fun w => J z w^2) μ :=
      hi.mono' ((hJ.comp (measurable_const.prodMk measurable_id)).pow_const _).aestronglyMeasurable
        (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hcap w)
    refine (integral_mono hJi hi hcap).trans ?_
    rw [integral_const_mul,integral_add hGi (integrable_const _),integral_const,probReal_univ,one_smul]
    have hz : ‖W (position z)‖^2 ≤ C.toReal^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hWb _) _
    have hRi : 1 ≤ R^(-1:ℝ) := by
      rw [Real.rpow_neg_one,← one_div]
      exact (one_le_div hR).2 hR₁
    have hc' := mul_le_mul_of_nonneg_left hRi (sq_nonneg C.toReal)
    have hs : D₀*((∫ w, G w ∂μ)+‖W (position z)‖^2) ≤ (L*X)^2*A*R^(-1:ℝ) := by
      have h := add_le_add hGa (hz.trans (by simpa using hc'))
      refine (mul_le_mul_of_nonneg_left h (by unfold D₀; positivity)).trans_eq ?_
      unfold D₀ A
      ring
    refine hs.trans_eq ?_
    unfold B
    simp only [mul_pow,Real.sq_sqrt hA]
    rw [← Real.rpow_mul_natCast hR.le,show (-(1:ℝ)/2)*((2:ℕ):ℝ) = -1 by norm_num]
    ring
  obtain ⟨hi,hFirst⟩ := cut_coul_slice_second_to_first (f := f) (s := s) (N := N)
    (K := J) hJ hcent hJb hB hRow
  have h0 (Z : Config N) : particleTransportDerivative D.T (D.S N) (fun _ _ => 0) s Z = 0 := by
    simp [particleTransportDerivative]
  have heq : cut_coul_mixture_outer D N s = fun z w => J z w + J w z := rfl
  refine ⟨⟨integrable_zero _ _ _,?_⟩,?_⟩
  · simpa only [h0,zero_add,heq] using hi
  · unfold microCoulombError
    have hL₀ : configL1Norm (D.F N) s (fun _ : Config N => 0) = 0 := by simp [configL1Norm]
    simp only [h0,heq,hL₀,mul_zero,zero_add]
    have hN₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    refine (mul_le_mul_of_nonneg_left hFirst (Real.rpow_nonneg hN₀.le _)).trans ?_
    have ha' := mul_le_mul_of_nonneg_left hRe
      (show 0 ≤ (N:ℝ)^(-coulombOmega)*(2*(L*X)*Real.sqrt A) by positivity)
    refine (show (N:ℝ)^(-coulombOmega)*B =
      ((N:ℝ)^(-coulombOmega)*(2*(L*X)*Real.sqrt A))*R^(-(1:ℝ)/2) by unfold B; ring).le.trans
      (ha'.trans_eq ?_)
    have hcancel : (N:ℝ)^(-coulombOmega)*(N:ℝ)^coulombOmega = 1 := by
      rw [← Real.rpow_add hN₀,neg_add_cancel,Real.rpow_zero]
    calc
      _ = ((N:ℝ)^(-coulombOmega)*(N:ℝ)^coulombOmega)*(2*L*Real.sqrt A*Real.sqrt 2*X) := by ring
      _ = _ := by rw [hcancel,one_mul]

end RieszChaos.ProofsB
