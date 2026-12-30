module

public import ChaosF.Section7.Proofs.ArrHatAdj
public import ChaosF.Section7.Proofs.ArrHatPartnerTime
public import ChaosF.Section7.Proofs.ArrHatGuarded
public import ChaosF.Section7.Proofs.HatTestsPairJets
public import ChaosF.Section7.Proofs.HatTestsCoarse
public import ChaosF.Section7.Proofs.ArrProbeScales
public import ChaosF.Section7.Proofs.ArrProbeMotion
public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section6.Proofs.OffsetsToProduct

/-! # Uniform linear growth of the translation on retained fast pairs -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

/-- Extract the exact positional and velocity budgets needed by the
conditional visit theorem, simultaneously for all offset arrays. -/
theorem arr_hat_partner_pair_jets (P : Prof) (hP : P.Ok) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → scBf N/4 ≤ spd F L false Zh i j →
      (∃ ξ₀ : Fin N → Pos, (∀ k, ‖ξ₀ k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh ξ₀) i j ≠ 0) →
      ∀ ξ : Fin N → Pos, (∀ k, ‖ξ k‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
        ‖Qhat F L χ Zh (shift Zh ξ) i j t‖ ≤ scRf N/2 ∧
        ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤ scBf N/32 := by
  obtain ⟨D,hD,N₁,h⟩ := q_derivatives_proof P hP χ hχ Bs T pad Cf cf A hA C m Cl ml
  obtain ⟨N₂,h₂⟩ := signed_incr_suffix_scales (4*D^2) 0
  refine ⟨max N₁ N₂, ?_⟩
  intro F N L hn hF hOut Zh S hS i hi j hj hij hfast hgate ξ hξ t ht
  obtain ⟨ξ₀,hξ₀,hm⟩ := hgate
  have hm' : 0 < F.mult L.I.a (shift Zh ξ₀) i j :=
    lt_of_le_of_ne (cap_mult_unit L.I.a _ (hF.prof.symm ▸ hP) i j).1 (Ne.symm hm)
  have hm'' : 0 < F.mult L.I.a (shift Zh ξ₀) j i := by rwa [cap_mult_symm]
  obtain ⟨hd, hjet, hv⟩ := h F N L (by omega) hF hOut Zh S hS i hi j hj hij ξ₀ hξ₀ hm' ξ hξ t ht
  have hd' := (h F N L (by omega) hF hOut Zh S hS j hj i hi hij.symm ξ₀ hξ₀ hm'' ξ hξ t ht).1
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) hF.two)
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) hF.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn0 _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn0 _
  have hB : 0 < scBf N := Real.rpow_pos_of_pos hn0 _
  have hT : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hgz : gz (-1) N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hpair : D*(dprime F L χ Zh i j+dprime F L χ Zh j i) ≤
      (2*D^2)*(scTau N*T0 L) := by
    have H := mul_le_mul_of_nonneg_left (add_le_add hd hd') hD.le
    refine H.trans ?_
    have h' := mul_le_mul_of_nonneg_right hgz (mul_nonneg hτ.le hT)
    nlinarith [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*D^2)]
  have H := h₂ N (by omega) L hOut.2.1
  simp only [pow_zero,mul_one] at H
  have hpos := hjet 0 (by decide)
  rw [norm_iteratedFDeriv_zero] at hpos
  simp only [Function.update_eq_self] at hpos
  refine ⟨hpos.trans (hpair.trans (by linarith [H.1])), ?_⟩
  have hvel : ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤ (2*D^2)*T0 L := by
    apply le_of_mul_le_mul_left _ hτ
    exact (hv.trans hpair).trans_eq (by ring)
  exact hvel.trans (by linarith [H.2.1])

private theorem arr_hat_partner_normalize {N : ℕ} {P : Prof} {F : Pred} (L : Restart N)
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
theorem arr_hat_partner_jets (P : Prof) (hP : P.Ok) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → scBf N/4 ≤ spd F L false Zh i j →
      (∃ ξ₀ : Fin N → Pos, (∀ k, ‖ξ₀ k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh ξ₀) i j ≠ 0) →
      ∀ ξ : Fin N → Pos, (∀ k, ‖ξ k‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
        ‖Qhat F L χ Zh (shift Zh ξ) i j t‖ ≤ scRf N/2 ∧
        ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤ scBf N/32 := by
  obtain ⟨N₀, h⟩ := arr_hat_partner_pair_jets P hP χ hχ Bs T pad Cf cf A hA C m 1 0
  refine ⟨N₀, ?_⟩
  intro F N L hn hF ho
  let L' : Restart N := {L with I := {L.I with P := likelihoodScale N}}
  have ho' : OutRestart P F L' (1 * logScale N ^ (0 : ℕ)) := by
    simpa only [pow_zero, mul_one] using arr_hat_partner_normalize L hF.two ho
  exact h F N L' hn hF ho'

/-- With a small omission, every translated fine pair has the linear correction bound used
in the past and future time localization. -/
theorem arr_hat_partner_grow_guard (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) :
    ∀ (a : ℝ), 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∀ z ≤ scRho N, ∀ i ∉ O, ∀ j ∉ O,
          Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') i j →
          ∀ t ∈ Icc L.I.b L.T',
            ‖if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t‖ ≤
              (scBf N/32) * (t - L.I.b) := by
  intro a ha
  obtain ⟨C, hC, m, Nc, hco⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl a ha
  obtain ⟨Nj, hjets⟩ := arr_hat_partner_jets P hP χ hχ Bs T pad Cf cf 20 le_rfl C m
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
    let Z := shift Zh ξ
    have hfast := (arr_probe_motion L.I.a Zh P Bs T pad Cf cf hF hexp hs hRbf ξ hξ i j hf.2.1).1
    intro t ht
    by_cases hm : F.mult L.I.a Z i j = 0
    · rw [if_pos hm, norm_zero]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)) (sub_nonneg.2 ht.1)
    · rw [if_neg hm]
      apply arr_hat_partner_qgrowth L χ P Bs T pad Cf cf Λ hF hL Zh Z i j _
      · intro u hu
        exact (hjets F N L (by omega) hF ⟨Λ, hL, hRest⟩ Zh S hS i hi' j hj' hf.1 hfast
          ⟨ξ, hξ, hm⟩ ξ hξ u hu).2
      · exact ht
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
