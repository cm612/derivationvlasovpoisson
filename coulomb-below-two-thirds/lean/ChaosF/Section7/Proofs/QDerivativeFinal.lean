module
public import ChaosF.Section7.Proofs.QDerivativeTime
public import ChaosF.Section7.Proofs.SignedIncrActualSuffixJets
public import ChaosF.Section7.Proofs.SignedIncrDprime
public import ChaosF.Section7.Proofs.SignedCoverBudgets
public import ChaosF.Section7.Proofs.SignedIncrAbsoluteScales
public import ChaosF.Section7.Proofs.SignedIncrSuffixScales
public import ChaosF.Section7.Proofs.CurShiftLaunchScales
public import ChaosF.Section7.OuterRestartDefs

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6 ChaosF.Proofs
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

/-- A polylogarithmic coarse degree is absorbed by one power of gz;
the positive multiplier provides the original gz^{-2} row budget. -/
theorem q_derivative_row_scale (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      250000/gz 2 N*(C*logScale N^m)≤250000*|C| * gz (-1) N := by
  obtain ⟨N₀,hN₀⟩ := pth_log_small 1 (eta/50) m (by norm_num [eta])
  refine ⟨N₀,?_⟩
  intro N hN hN₂
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hg : 0<gz 2 N := Real.rpow_pos_of_pos hn _
  have hg1 : 0<gz 1 N := Real.rpow_pos_of_pos hn _
  have hlog := hN₀ N hN
  have hlog' : logScale N^m≤gz 1 N := by
    have H : logScale N^m/gz 1 N≤1/2 := by simpa [gz] using hlog
    exact ((div_le_one hg1).mp (H.trans (by norm_num)))
  have he : gz (-1) N*gz 2 N=gz 1 N := by
    unfold gz
    rw [←Real.rpow_add hn]
    congr 1
    ring
  have hlog'' : logScale N^m/gz 2 N≤gz (-1) N := by apply (div_le_iff₀ hg).mpr; rwa [he]
  calc
    _ ≤ 250000/gz 2 N*(|C| * logScale N^m) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (zero_le_one.trans (RepulsiveChaos.StepRest.step_logScale_one_le hN₂)) _)) (by positivity)
    _ = 250000*|C| * (logScale N^m/gz 2 N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog'' (by positivity)

set_option maxHeartbeats 750000 in
/-- Exact q_derivatives interface. Spatial jets are those of the
actual unrestricted probe; the time derivative is on the original
suffix, also at its endpoints. -/
theorem q_derivatives_proof (P : Prof) (hP : P.Ok) (χ : ℝ→ℝ) (_hχ : RadialCutoff χ)
    (Bs : ℕ→ℝ) (T pad Cf cf A : ℝ) (_hA : 20≤A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ ξ₀ : Fin N → Pos, (∀ l, ‖ξ₀ l‖ ≤ 1) →
      0 < F.mult L.I.a (shift Zh ξ₀) i j → ∀ ξ : Fin N → Pos, (∀ l, ‖ξ l‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
        dprime F L χ Zh i j ≤ C' * (gz (-1) N * (scTau N * T0 L)) ∧
        (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun x : Pos => Qhat F L χ Zh (shift Zh (Function.update ξ j x)) i j t) (ξ j)‖ ≤ C' * (dprime F L χ Zh i j + dprime F L χ Zh j i)) ∧
        scTau N * ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤ C' * (dprime F L χ Zh i j + dprime F L χ Zh j i) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,by norm_num,0,fun F N L _ hF=>False.elim (hpad hF.env.data.pad_pos)⟩
  by_cases hCf : 0≤Cf
  swap
  · exact ⟨1,by norm_num,0,fun F N L _ hF=>False.elim (hCf hF.env.data.C_pos.le)⟩
  obtain ⟨K,K₀,hK,hK₀,hjets⟩ := signed_incr_actual_suffix_jets Cf pad hCf hpad Bs
  let D := 1+Real.exp (max 1 Cf)
  let Kv := 216*max 0 (Bs 1)*D
  have hD : 0<D := by unfold D; positivity
  have hKv : 0≤Kv := by unfold Kv; positivity
  let K' := 1+K+Kv+250000*|C|
  have hK' : 0<K' := by unfold K'; positivity
  obtain ⟨N₁,h₁⟩ := signed_incr_absolute_scales
  obtain ⟨N₂,h₂⟩ := signed_incr_suffix_scales (2*K₀+2*D) 0
  obtain ⟨N₃,h₃⟩ := cur_shift_launch_scales Cf pad hpad Bs
  obtain ⟨N₄,h₄⟩ := q_derivative_row_scale C m
  refine ⟨K',hK',N₁+N₂+N₃+N₄,?_⟩
  intro F N L hN hF hOut Zh S hS i hi j hj hij ξ₀ hξ₀ hm ξ hξ t ht
  have hP' : F.P.Ok := hF.prof.symm ▸ hP
  have hN₂ := hF.two
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  obtain ⟨hRτ,hΓ,hf,hy,hu,_,_⟩ := h₁ N (by omega) hN₂
  obtain ⟨_,_,_,hexp,_,_,_,_,_,hτ0,hτpad,_,_,_,_,_,_,_,_⟩ := h₃ N (by omega) F.E.β hF.env.beta
  have hτs : scTau N≤min 1 (pad/2) := le_min (by linarith) hτpad
  have hT : 0≤T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hsmall := (h₂ N (by omega) L hOut.2.1).1
  simp only [pow_zero,mul_one] at hsmall
  have hsm₁ : 2*K₀*scTau N*T0 L≤scRf N := by nlinarith [mul_nonneg (mul_nonneg hD.le hτ.le) hT]
  have hsm₂ : 2*D*scTau N*T0 L≤scRf N := by nlinarith [mul_nonneg (mul_nonneg hK₀.le hτ.le) hT]
  have hd₁ := signed_incr_dprime_bound L χ P Bs T pad Cf cf A (C*logScale N^m)
    hF hP' hOut.1 Zh ξ₀ hξ₀ hexp hR hτ hf hy hu S hS i j hi hm
  have hd₁' : dprime F L χ Zh i j≤250000*|C| * (gz (-1) N*(scTau N*T0 L)) := by
    refine hd₁.trans ((mul_le_mul_of_nonneg_right (h₄ N (by omega) hN₂) (mul_nonneg hτ.le hT)).trans_eq ?_)
    ring
  have hdp : 0≤dprime F L χ Zh i j+dprime F L χ Zh j i := by
    exact edge_dprime_nonneg L χ Zh (i,j)
  have hb' : ξ j∈ball (0:Pos) 3 := by rw [mem_ball,dist_zero_right]; exact (hξ j).trans_lt (by norm_num)
  obtain ⟨_,hjet⟩ := hjets L χ P T cf hF hP' hOut.1 hOut.2.1 hτ hτs hR hRτ hexp hsm₁ hΓ Zh ξ ξ₀ hξ hξ₀ j i j hm t ht
  have hV := (signed_incr_Q_velocity_bound L χ P Bs T pad Cf cf hF hP' hOut.1 hOut.2.1 Zh ξ₀ ξ hξ₀ hξ hexp hΓ hsm₂ i j hm t ht).2.2
  have htime := q_derivative_time L P Bs T pad Cf cf _ hF hOut.1 χ Zh (shift Zh ξ) i j t ht
  have hgz : 0≤gz (-1) N := Real.rpow_nonneg hn.le _
  have hK'C : 250000*|C|≤K' := by unfold K'; linarith
  have hK'K : K≤K' := by unfold K'; linarith [abs_nonneg C]
  have hK'v : Kv≤K' := by unfold K'; linarith [abs_nonneg C]
  refine ⟨hd₁'.trans (mul_le_mul_of_nonneg_right hK'C (mul_nonneg hgz (mul_nonneg hτ.le hT))), ?_, ?_⟩
  · intro k hk
    have H := hjet (ξ j) hb' k hk
    change ‖iteratedFDeriv ℝ k (fun x : Pos => Qhat F L χ Zh (shift Zh (Function.update ξ j x)) i j t) (ξ j)‖≤_ at H
    exact H.trans (mul_le_mul_of_nonneg_right hK'K hdp)
  · rw [htime.deriv]
    exact hV.trans (mul_le_mul_of_nonneg_right hK'v hdp)

end ChaosF.S7
