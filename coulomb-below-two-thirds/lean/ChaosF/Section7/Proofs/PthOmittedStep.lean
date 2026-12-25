module

public import ChaosF.Section7.Proofs.PthShortLog
public import ChaosF.Section7.Proofs.PthShortRetained
public import ChaosF.Section7.Proofs.PthLargeWork
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section7.Proofs.PthShiftSmall

/-! # Short-step errors at an endpoint of a pair (L7507–7560) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_short_both (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) (miss : Bool) :
    AlongPath P Bs T pad Cf cf χ fun F L Z U κ K e Λ₂ c S₀ S =>
      SmallUpTo F L Z U κ K e Λ₂ c S (pth_short_error F L Z χ S₀ S miss) := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨K₀,c₂,hc₂,hstep⟩ := pth_shift_small P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  refine ⟨K₀,c₂,hc₂,?_⟩
  intro K hK e he
  obtain ⟨κ₀,Ct₀,mt₀,htest⟩ := hstep K hK e he
  refine ⟨max κ₀ 2,Ct₀,mt₀,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  have hk : 2 ≤ κ := (le_max_right _ _).trans hκ
  obtain ⟨_,cq,_,hcq,_,Nq,hQ⟩ := htest κ ((le_max_left _ _).trans hκ) Ct hCt mt hmt c₁ C₁ m₂ hc₁
  let A := 224 * (2 + max 0 (Bs 0)) * (4 * |Cf|)
  have hA : 0 ≤ A := by unfold A; positivity
  let D := 16 * A * (3 + 2 * |Cf|) * |C₁|^3
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨Na,ha⟩ := pth_short_gain D Cl ml (1 + m₂*3) hD
  obtain ⟨Nb,hb⟩ := pth_short_gain (512 * 72 * (2 + |Cf|) * C₁^2) Cl ml (1 + m₂*2)
    (by positivity)
  obtain ⟨Nr,hr⟩ := cap_small_power cq (1/32) hcq (by norm_num)
  obtain ⟨Ns,hs⟩ := pth_work_scales Cf
  obtain ⟨Nk,hprobe⟩ := probe_scales Cf κ (by linarith) Bs
  obtain ⟨Ne,hcore⟩ := miss_core_small
  obtain ⟨Nl,hlog⟩ := pth_short_log Cf
  refine ⟨1 + D, 1/100, by positivity, by norm_num, 1 + m₂*3,Na+Nb+Nr+Ns+Nk+Ne+Nl+Nq,?_⟩
  intro F N L Z U S₀ S hN hF h
  have hn := (hF false).two
  have hE := (hF false).env
  have ht : L.I.InTime F.E.T :=
    ⟨(hF false).ok.start.trans h.ok.start,h.ok.order,
      h.ok.suffix.trans (h.ok.stop.trans (hF false).ok.stop),h.ok.len⟩
  have hscale : L.I.Scales := by
    rcases h.ok.level with ho|hi
    · exact .inr (.inl ⟨ho.1,ho.2.1⟩)
    · exact .inl ⟨hi.1,hi.2.1⟩
  obtain ⟨hh,hh₁,hd,hdh,_⟩ := miss_step_scales L.I hn hscale
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hδ : (N : ℝ)^(-c₀) * L.I.d ≤ L.I.h :=
    (mul_le_of_le_one_left hd.le (Real.rpow_le_one_of_one_le_of_nonpos hn₁
      (neg_nonpos.mpr hc₀.le))).trans hdh
  have hed : F.E.ε N ≤ L.I.d / 4 :=
    (hcore N (by omega) hn F.E.β hE.beta L.I hscale).trans (by linarith)
  have hP₀ := (show 0 < likelihoodScale N by unfold likelihoodScale; positivity).trans_le h.ok.allow.1
  have hΛ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h.missing) hP₀
  have hρ : 0 ≤ scRho N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hg,hM⟩ := hlog N (by omega)
  obtain ⟨C,hC,hcov⟩ := pth_short_centers F L Z P Bs T pad Cf cf _ hn hF h ht hh hh₁
  refine ⟨pth_short_drop L Z C,fun _ _ h' => Or.symm h',?_,?_⟩
  · intro b
    have hq := hQ F N L Z U S₀ S (by omega) hF h
    obtain ⟨hsmall,_,hR⟩ := hs N (by omega) hn
    have hr' := hr N (by omega)
    have hkρ := (hprobe N (by omega) hn).2.2.1
    refine (pth_short_deletion F L Z U χ P Bs T pad Cf cf hP hn hF h ht hh hh₁ hδ
      hg hk hkρ hΛ A hA C b ?_ ?_).trans (pth_short_cost_const L hn F A Cf C₁ m₂ hA hP₀.le
        hh hΛ C hC (ha N (by omega) hn L.I hscale hP₀.le h.ok.allow.2 _ (by positivity) ?_))
    · intro i hi j hj hij
      exact pth_large_work F L Z U P Bs T pad Cf cf _ κ cq hP hn hF h.ok h.sol
        hk hr' hsmall hR b i j hij (hq i hi j hj hij)
    · intro i hi j hj hij hμ t ht'
      obtain ⟨_,_,_,hq'⟩ := hq i hi j hj hij hμ
      exact (hq' t ht').2.1.trans (mul_le_of_le_one_left hρ (hr'.trans (by norm_num)))
    · have hL : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
      have hs₀ : 0 ≤ powScale (-20000) N := Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact (pth_short_scale hn L.I hscale).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hs₀)
          (mul_nonneg hL hh.le))
  · intro b z hz
    have hcharge : 0 ≤ charge N := by unfold charge; positivity
    refine (pth_short_retained F L Z χ P Bs T pad Cf cf hF hχ hn ht hh hh₁ hd hdh hed
      (pth_short_radius hn L.I hscale) hδ hg hM h hcov hΛ K e miss b z hz).trans
      (pth_short_sum_const L Cf C₁ m₂ z (hb N (by omega) hn L.I hscale hP₀.le h.ok.allow.2 _
        (by positivity) ?_))
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact pth_short_column_scale hn L.I hscale F.E hE.beta z hz.1

theorem pth_omitted_step (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.ℓ * (stepRem F L Z back Sᶜ i j + stepRem F L Z back Sᶜ j i + pastDiff F L Z Sᶜ i j + pastDiff F L Z Sᶜ j i) :=
  pth_short_both P Bs T pad Cf cf χ hP hχ false

theorem pth_omitted_miss (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c S₀ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun _ _ i j => L.ℓ * ∑ back : Bool, (L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ i + L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ j) :=
  pth_short_both P Bs T pad Cf cf χ hP hχ true

end ChaosF.Proofs
