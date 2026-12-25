module

public import ChaosF.Section7.Proofs.ArrHatAdj
public import ChaosF.Section7.Proofs.HatTestsPairJets
public import ChaosF.Section7.Proofs.HatTestsCoarse
public import ChaosF.Section7.Proofs.ArrProbeScales
public import ChaosF.Section7.Proofs.ArrProbeMotion
public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section6.Proofs.OffsetsToProduct

/-! # Coarse components for translated fine visits -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

private theorem arr_hat_restart_normalize {N : ℕ} {P : Prof} {F : Pred} (L : Restart N)
    (hN : 2 ≤ N) (ho : ∃ R, OutRestart P F L R) :
    OutRestart P F {L with I := {L.I with P := likelihoodScale N}} 1 := by
  obtain ⟨R, hOk, hOuter, hEm, hT⟩ := ho
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh : 0 < L.I.h := by rw [hOuter.1]; exact Real.rpow_pos_of_pos hN0 _
  have hp : likelihoodScale N ≤ pPlus L.I.h N := by
    unfold pPlus muPlus
    apply le_mul_of_one_le_right (by unfold likelihoodScale; positivity)
    have hc0 : 0 ≤ hc L.I.h N := by
      unfold hc
      exact le_min hh.le (by unfold scD scW powScale; positivity)
    linarith [div_nonneg hh.le hc0]
  refine ⟨⟨hOk.level, hOk.start, hOk.order, hOk.len, hOk.suffix, hOk.stop, hOk.suffix_len,
    ⟨le_rfl, ?_⟩, hOk.em_mem, hOk.em_one, hOk.em_zero, hOk.em_meas⟩, hOuter, hEm, hT⟩
  simpa only [one_mul] using hp

/-- The jet bounds depend on the restart geometry, with the allowance set to its lower bound. -/
theorem arr_hat_jets (P : Prof) (hP : P.Ok) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → scBf N/4 ≤ spd F L false Zh i j →
      (∃ ξ₀ : Fin N → Pos, (∀ k, ‖ξ₀ k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh ξ₀) i j ≠ 0) →
      ∀ ξ : Fin N → Pos, (∀ k, ‖ξ k‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
        ‖Qhat F L χ Zh (shift Zh ξ) i j t‖ ≤ scRf N/2 ∧
        ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤ spd F L false Zh i j := by
  obtain ⟨N₀, h⟩ := hat_tests_pair_jets P hP χ hχ Bs T pad Cf cf A hA C m 1 0
  refine ⟨N₀, ?_⟩
  intro F N L hn hF ho
  let L' : Restart N := {L with I := {L.I with P := likelihoodScale N}}
  have ho' : OutRestart P F L' (1 * logScale N ^ (0 : ℕ)) := by
    simpa only [pow_zero, mul_one] using arr_hat_restart_normalize L hF.two ho
  exact h F N L' hn hF ho'

private theorem arr_hat_adj_visit {N : ℕ} (F : Pred) (L : Restart N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) (hκ : 0 ≤ κ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hs : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 2)
    (hRbf : 16 * scRf N ≤ scBf N) (hκR : (2 * κ) * scRho N ≤ scRf N)
    (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (i j : Fin N) (z : ℝ) (hz : z ≤ scRho N)
    (hjet : i ≠ j → scBf N/4 ≤ spd F L false Zh i j →
      F.mult L.I.a (shift Zh ξ) i j ≠ 0 → ∀ t ∈ Icc L.I.b L.T',
      ‖Qhat F L χ Zh (shift Zh ξ) i j t‖ ≤ scRf N/2)
    (hf : Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z
      (Icc L.I.b L.T') i j) :
    j ∈ F.ccomp L.I.a (shift Zh ξ) 20 i ∧ i ∈ F.ccomp L.I.a (shift Zh ξ) 20 j := by
  let Z := shift Zh ξ
  obtain ⟨hne, hfast, t, ht, hy⟩ := hf
  have hfast' := (arr_probe_motion L.I.a Zh P Bs T pad Cf cf hF hexp hs hRbf ξ hξ i j hfast).1
  let Q := if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  have hR : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hQ : ‖Q‖ ≤ scRf N / 2 := by
    by_cases hm : F.mult L.I.a Z i j = 0
    · simpa only [Q, ite_eq_left hm, norm_zero] using (div_nonneg hR (by norm_num : 0 ≤ (2 : ℝ)))
    · simpa only [Q, ite_eq_right hm] using hjet hne hfast' hm t ht
  have hy' : ‖ypos F L false Z i j t + Q‖ ≤ κ*z := hy
  have hy₀ := norm_sub_le (ypos F L false Z i j t + Q) Q
  rw [add_sub_cancel_right] at hy₀
  have hrad := mul_le_mul_of_nonneg_left hz hκ
  have ht' : t ∈ Icc L.I.a F.θ := ⟨hL.order.trans ht.1, ht.2.trans hL.stop⟩
  have herr := (cap_pred_rel_errors L.I.a Z P Bs T pad Cf cf hF i j t ht').1
  change ‖ypos F L false Z i j t - (F.rel L.I.a Z i j t).1‖ ≤ _ at herr
  have htα : t ∈ Icc F.α F.θ := ⟨hL.start.trans ht'.1, ht'.2⟩
  have htriangle := norm_sub_le (ypos F L false Z i j t)
    (ypos F L false Z i j t - (F.rel L.I.a Z i j t).1)
  rw [sub_sub_cancel] at htriangle
  have hadj : (F.cgraph L.I.a Z 20).Adj i j := (SimpleGraph.fromRel_adj _ _ _).2
    ⟨hne, Or.inl ⟨t, htα, by linarith⟩⟩
  exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.reachable⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.reachable.symm⟩⟩

theorem arr_hat_adj (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) :
    arr_hat_Adj P Bs T pad Cf cf κ χ := by
  intro a ha
  obtain ⟨C, hC, m, Nc, hco⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl a ha
  obtain ⟨Nj, hjets⟩ := arr_hat_jets P hP χ hχ Bs T pad Cf cf 20 le_rfl C m
  obtain ⟨_, _, Nd, hd⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨Ns, hsc⟩ := arr_probe_scales Cf (2 * κ) (by linarith) Bs
  refine ⟨C, hC, m, Nc + Nj + Nd + Ns, ?_⟩
  intro F N L hn hF ho
  obtain ⟨G, hG, hcoarse⟩ := hco F N L.I.a (by omega) hF
  obtain ⟨_, hprob, hunit, _⟩ := hd F N L.I.a (by omega) hF
  obtain ⟨hexp, _, hκR, _, hs, hRbf⟩ := hsc N (by omega) hF.two
  obtain ⟨Λ, hL, hRest⟩ := ho
  let U : Set (Fin N → Pos) := {ξ | ∀ k, ‖ξ k‖ ≤ 1}
  have hU : MeasurableSet U := by
    have he : U = ⋂ k : Fin N, {ξ : Fin N → Pos | ‖ξ k‖ ≤ 1} := by
      ext ξ
      simp [U]
    rw [he]
    exact MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k).norm measurable_const
  refine ⟨G ×ˢ U, hG.1.prod hU, ?_, G, hG.1, ?_, ?_⟩
  · rintro ⟨Zh, ξ⟩ ⟨hZh, hξ⟩
    dsimp only
    obtain ⟨S, hS⟩ := hcoarse Zh hZh
    refine ⟨Sᶜ, hS.missing, ?_⟩
    intro z hz i hi j hj hf
    have hi' : i ∈ S := by simpa using hi
    have hj' : j ∈ S := by simpa using hj
    apply arr_hat_adj_visit F L P Bs T pad Cf cf κ χ (by linarith) hF hL hexp hs hRbf hκR Zh ξ hξ i j z hz _ hf
    intro hne hfast hm t ht
    exact (hjets F N L (by omega) hF ⟨Λ, hL, hRest⟩ Zh S hS i hi' j hj' hne hfast
      ⟨ξ, hξ, hm⟩ ξ hξ t ht).1
  · simpa only [one_mul] using hG.2
  · intro Zh hZh
    let (i : Fin N) : IsProbabilityMeasure (F.offLaw N L.I.a (Zh i)) := hprob _
    have h := op_unit_ae (ν := fun i => F.offLaw N L.I.a (Zh i)) (fun i => hunit (Zh i))
    have he : {ξ | (Zh, ξ) ∉ G ×ˢ U} = {ξ | ¬ ∀ k, ‖ξ k‖ ≤ 1} := by
      ext ξ
      simp [U, hZh]
    rw [he, ae_iff.mp h]
    exact zero_le

end ChaosF.Proofs
