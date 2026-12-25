module

public import ChaosF.Section7.Proofs.ArrHatMass
public import ChaosF.Section7.Proofs.ArrHatAdjProof
public import ChaosF.Section7.Proofs.HatTestsPairWeights
public import ChaosF.Section7.Proofs.SignedIncrAbsoluteScales
public import ChaosF.Section7.Proofs.PthScales

/-! # Uniform row and jet bounds for translated fine visits -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

private theorem arr_hat_guard_budget (Bs : ℕ → ℝ) (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (250000 / gz 2 N) * (C * logScale N ^ m) ≤ 1 ∧
      (4320 * max 0 (Bs 1)) * ((250000 / gz 2 N) * (C * logScale N ^ m)) ≤ 1/4 := by
  obtain ⟨N₁, h₁⟩ := pth_log_small (250000*C) (2*(eta/50)) m (by norm_num [eta])
  obtain ⟨N₂, h₂⟩ := pth_log_small (4*(4320*max 0 (Bs 1))*(250000*C)) (2*(eta/50)) m (by norm_num [eta])
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h₁' := h₁ N (by omega)
  have h₂' := h₂ N (by omega)
  change (250000*C)*logScale N^m/gz 2 N ≤ 1/2 at h₁'
  change (4*(4320*max 0 (Bs 1))*(250000*C))*logScale N^m/gz 2 N ≤ 1/2 at h₂'
  constructor
  · linarith only [h₁', show (250000/gz 2 N)*(C*logScale N^m) =
      250000*C*logScale N^m/gz 2 N by ring]
  · linarith only [h₂', show (4*(4320*max 0 (Bs 1))*(250000*C))*logScale N^m/gz 2 N =
      4*((4320*max 0 (Bs 1))*((250000/gz 2 N)*(C*logScale N^m))) by ring]

theorem arr_hat_guarded (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) :
    arr_hat_Guarded P Bs T pad Cf cf κ χ := by
  intro a ha
  obtain ⟨C, hC, m, Nc, hco⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl a ha
  obtain ⟨Nj, hjets⟩ := arr_hat_jets P hP χ hχ Bs T pad Cf cf 20 le_rfl C m
  obtain ⟨_, _, Nd, hd⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨Ns, hsc⟩ := arr_probe_scales Cf κ (by linarith) Bs
  obtain ⟨Nr, hr⟩ := arr_hat_guard_budget Bs C m
  obtain ⟨Na, habs⟩ := signed_incr_absolute_scales
  obtain ⟨Nt, ht0⟩ := signed_incr_suffix_scales (2*(216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))) 0
  refine ⟨C, hC, m, Nc + Nj + Nd + Ns + Nr + Na + Nt, ?_⟩
  intro F N L hn hF ho
  obtain ⟨G, hG, hcoarse⟩ := hco F N L.I.a (by omega) hF
  obtain ⟨_, hprob, hunit, _⟩ := hd F N L.I.a (by omega) hF
  obtain ⟨hexp, _, _, _, hs, hRbf⟩ := hsc N (by omega) hF.two
  obtain ⟨hbudget, hbudget'⟩ := hr N (by omega)
  obtain ⟨_, _, hyf, hyv, huv, _, _⟩ := habs N (by omega) hF.two
  obtain ⟨Λ, hL, hRest⟩ := ho
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) hF.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hshift : 2*(216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*(scTau N*T0 L) ≤ scRf N/2 := by
    have H := (ht0 N (by omega) L hRest.1).1
    simp only [pow_zero, mul_one] at H
    linarith only [H, hR]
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
    refine ⟨Sᶜ, hS.missing, hξ, ?_⟩
    intro z _ i hi j hj hf
    have hi' : i ∈ S := by simpa using hi
    have hj' : j ∈ S := by simpa using hj
    let Z := shift Zh ξ
    have hrev : Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') j i :=
      (hat_tests_fine_symm (F := F) L χ Zh Z κ z i j _).1 hf
    have hfast : scBf N/4 ≤ spd F L false Zh j i :=
      (arr_probe_motion L.I.a Zh P Bs T pad Cf cf hF hexp hs hRbf ξ hξ j i hrev.2.1).1
    refine ⟨⟨hfast, ?_, ?_⟩, ?_⟩
    · rintro ⟨η, hη, hm⟩
      let M : Fin 1 → Fin N × Fin N := fun _ => (j,i)
      have hm' : 0 < F.mult L.I.a (shift Zh η) j i := lt_of_le_of_ne
        (cap_mult_unit L.I.a _ (hF.prof.symm ▸ hP) j i).1 hm.symm
      exact (hat_tests_translated_row_guard L χ P Bs T pad Cf cf 20 _ hF
        (hF.prof.symm ▸ hP) hL Zh S hS M 0 hj' hi' η hη hm' hexp hR hτ hyf hyv huv
        hbudget hbudget' hshift).2.2.1
    · exact hjets F N L (by omega) hF ⟨Λ, hL, hRest⟩ Zh S hS j hj' i hi' hrev.1 hfast
    · simpa only [arr_hat_visit, Fine, one_mul] using hrev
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
