module

public import RieszChaos.ProofsB.SignCore.SgeWeightForce
public import RieszChaos.ProofsB.Cut.PathGood

/-! # The error of the centred force process under a scaled displacement -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators

namespace RieszChaos.ProofsB

theorem sge_force_row_move {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Icc 0 T)
    {l : ℝ} (hl : 0 < l) (hlh : l ≤ signH row N) (hbl : signBPrime row N ≤ l)
    (hQ : PredictionScaledForceDerivInput α χ row N l 1)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ t ∈ profileTimeInterval T, ∀ x y, ‖rieszField α f t x - rieszField α f t y‖ ≤ L * ‖x-y‖)
    (Z W : Config N) (i j k : Fin N) {ε u : ℝ} (hε0 : 0 ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ l / 2)
    (hu : u ∈ Icc 0 (signH row N))
    (hrel : ∀ a, ∀ v ∈ Icc 0 (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N) (independentRel flow.Φ s v (W i) (W a)) -
        scalePhase (signBPrime row N) (signH row N) (independentRel flow.Φ s v (Z i) (Z a))‖ ≤ ε)
    (hpos : ∀ v ∈ Icc 0 (signH row N),
      ‖position (independentRel flow.Φ s v (W i) (Z i))‖ ≤ signBPrime row N * ε) :
    (signH row N / l) *
      ‖predictionForceProcess α T χ f row flow s N l i j k u W -
        predictionForceProcess α T χ f row flow s N l i j k u Z‖ ≤
        (9 * hQ.C 1 * ε) * predictionHSum row N l flow.Φ s i j k Z + L * ε * (signH row N)^2 := by
  let b := signBPrime row N
  let h := signH row N
  let I := predictionOmitIndex i j k
  let A := 9 * hQ.C 1 * ε
  let Q (V : Config N) v a :=
    let p := independentRel flow.Φ s v (V i) (V a)
    predictionQ α χ row N l p.1 p.2
  let M v a := predictionMAt row N l flow.Φ s v (Z i) (Z a)
  let F V v := predictionForceIntegrand α T χ f row flow s N l i j k v V
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos' row hN
  have hh1 : h ≤ 1 := signH_le_one'' row hrow hN
  have hA : 0 ≤ A := by dsimp [A]; have := hQ.C_nonneg 1; positivity
  have hM0 (v) (a : Fin N) : 0 ≤ M v a :=
    zero_le_one.trans (predictionM_ge_one row hN hl _ _)
  have hMc (a : Fin N) : ContinuousOn (fun v => M v a) (Icc 0 h) :=
    continuousOn_predictionMAt_ind flow.characteristic hs hf.hT.le hh1 row N l hN hl _ _
  have hF (V : Config N) : IntervalIntegrable (F V) volume 0 u :=
    ((cut_path_cont_integrand hα hf hχ row hrow flow hN hs l i j k V).mono
      (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
  have hpt (v : ℝ) (hv : v ∈ Icc 0 u) :
      ‖F W v - F Z v‖ ≤ (A * b / (N:ℝ)) * (∑ a ∈ I, M v a) + L * b * ε := by
    have hv' : v ∈ Icc 0 h := ⟨hv.1, hv.2.trans hu.2⟩
    have htv := s_add_mem_profileTimeInterval hs ⟨hv.1, hv'.2.trans hh1⟩
    have hfield : ‖rieszField α f (s+v) (position (independentPath flow.Φ s v (W i))) -
        rieszField α f (s+v) (position (independentPath flow.Φ s v (Z i)))‖ ≤ L * b * ε := by
      refine (hLip _ htv _ _).trans ?_
      exact (mul_le_mul_of_nonneg_left (hpos v hv') hL).trans_eq (by ring)
    have he : F W v - F Z v =
        ((N:ℝ)⁻¹ • ∑ a ∈ I, (Q W v a - Q Z v a)) -
          (rieszField α f (s+v) (position (independentPath flow.Φ s v (W i))) -
          rieszField α f (s+v) (position (independentPath flow.Φ s v (Z i)))) := by
      simp only [F, predictionForceIntegrand, htv, ite_true, profileRieszField,
        predictionForceSum, one_div, Finset.sum_sub_distrib, smul_sub, I, Q, position, velocity]
      change _ = _
      abel
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hfield)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
    calc
      _ ≤ (N : ℝ)⁻¹ * (∑ a ∈ I, ‖Q W v a - Q Z v a‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * (∑ a ∈ I, (A*b) * M v a) := by
        gcongr with a _
        exact sge_pair_force_move hχ hrow hd hN hl hlh hQ _ _ hε0 hε (hrel a v hv')
      _ = _ := by rw [← Finset.mul_sum]; ring
  let m := fun v => ∑ a ∈ I, M v a
  have hmc : ContinuousOn m (Icc 0 h) :=
    continuousOn_finsetSum I (fun a _ => hMc a)
  have hmi : IntervalIntegrable m volume 0 h := hmc.intervalIntegrable_of_Icc hh.le
  have hmiu : IntervalIntegrable m volume 0 u :=
    (hmc.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
  have hm_int : h / (N:ℝ) * (∫ v in (0:ℝ)..h, m v) =
      predictionHSum row N l flow.Φ s i j k Z := by
    change h / (N:ℝ) * (∫ v in (0:ℝ)..h, ∑ a ∈ I, M v a) = _
    rw [intervalIntegral.integral_finsetSum (fun a _ => (hMc a).intervalIntegrable_of_Icc hh.le),
      Finset.mul_sum]
    rfl
  have hmle := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hu.1 hu.2
    (ae_of_all _ fun v => Finset.sum_nonneg fun a _ => hM0 v a) hmi
  have hbound := intervalIntegral.norm_integral_le_of_norm_le hu.1
    (ae_of_all _ fun v hv => hpt v ⟨hv.1.le, hv.2⟩)
    ((hmiu.const_mul (A*b/(N:ℝ))).add intervalIntegrable_const)
  rw [intervalIntegral.integral_add (hmiu.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hbound
  have hrec : (A*b/(N:ℝ)) * (∫ v in (0:ℝ)..u, m v) + u * (L*b*ε) ≤
      (A*b/(N:ℝ)) * (∫ v in (0:ℝ)..h, m v) + h * (L*b*ε) :=
    add_le_add (mul_le_mul_of_nonneg_left hmle (by positivity))
      (mul_le_mul_of_nonneg_right hu.2 (by positivity))
  change (h / l) * ‖(∫ v in (0:ℝ)..u, F W v) - ∫ v in (0:ℝ)..u, F Z v‖ ≤ _
  rw [← intervalIntegral.integral_sub (hF W) (hF Z)]
  refine (mul_le_mul_of_nonneg_left (hbound.trans hrec) (by positivity)).trans ?_
  have hsum : 0 ≤ predictionHSum row N l flow.Φ s i j k Z := by
    rw [← hm_int]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hh.le fun v _ =>
      Finset.sum_nonneg fun a _ => hM0 v a)
  calc
    _ = (b/l) * (A * predictionHSum row N l flow.Φ s i j k Z + L * ε * h^2) := by
      rw [← hm_int]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hl).2 hbl)

#print axioms sge_force_row_move

end RieszChaos.ProofsB
