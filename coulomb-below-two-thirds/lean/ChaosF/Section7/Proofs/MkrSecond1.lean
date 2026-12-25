module

public import ChaosF.Section6.Proofs.FrozenShellMean
public import ChaosF.Section6.Proofs.FrozenSecondAbstract
public import ChaosF.Section6.Proofs.OffsetDensity

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs

theorem mkr_shell_count_log (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ : BetaRange β) :
    Real.logb 2 (scRho N/coreRadius β N)+2 ≤ ((Real.log 2)⁻¹+2)*logScale N := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₀ : (0:ℝ) < N := by linarith
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos h₀ _
  have hρ' : scRho N ≤ 1 := by
    unfold scRho powScale
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [eta] : ((-565751:ℤ):ℝ)*eta ≤ 0)).trans_eq (Real.rpow_zero _)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos h₀ _
  have he : (N:ℝ)⁻¹ ≤ coreRadius β N := by
    rw [←Real.rpow_neg_one,coreRadius]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith [hβ.2])
  have hh : scRho N / coreRadius β N ≤ 2*(N:ℝ) := by
    refine (div_le_div_of_nonneg_right hρ' hε.le).trans ?_
    have hh := div_le_div_of_nonneg_left zero_le_one (inv_pos.mpr h₀) he
    have hh' : 1/coreRadius β N ≤ (N:ℝ) := by simpa only [one_div,inv_inv] using hh
    linarith
  have hlog : Real.log (scRho N / coreRadius β N) ≤ logScale N :=
    Real.log_le_log (div_pos hρ hε) hh
  have hL : 1 ≤ logScale N := RepulsiveChaos.StepRest.step_logScale_one_le hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h2L : (2:ℝ) ≤ 2*logScale N := by linarith
  unfold Real.logb
  calc
    _ ≤ logScale N / Real.log 2 + 2 :=
      add_le_add (div_le_div_of_nonneg_right hlog hlog2.le) le_rfl
    _ ≤ logScale N / Real.log 2 + 2*logScale N := add_le_add le_rfl h2L
    _ = _ := by rw [div_eq_mul_inv]; ring

set_option maxHeartbeats 800000 in
theorem mkr_frozen_second_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), IsMatching M → (∀ e, F.Cand s Zh A (Icc F.α F.θ) (M e).1 (M e).2) → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (e : Fin n) (ω : Fin n → Pos × Pos),
        ∫ x, F.Xval s Zh (Icc t₁ t₂) M ξ Finset.univ (Function.update ω e x) e ^ 2 ∂(F.pairLaw s Zh M e) ≤ C' * logScale N * (charge N / scRho N) * F.Jw s Zh (A + 1) (F.hor N) (M e).1 (M e).2 := by
  by_cases hcf : 0 < Cf
  swap
  · exact ⟨1,one_pos,1,fun F N s _ h => (hcf h.env.data.C_pos).elim⟩
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1,one_pos,1,fun F N s _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨N₁,h₁⟩ := cap_scales Cf
  obtain ⟨N₂,h₂⟩ := nc_small_scales Cf
  obtain ⟨N₃,h₃⟩ := cap_small_power (100194*eta) (pad/2) (by norm_num [eta]) (half_pos hpad)
  obtain ⟨_,_,N₄,h₄⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨D,hD,N₅,h₅⟩ := frozen_probe_duration P hP Bs T pad Cf cf A hA
  let K := 16*Cf*(2+max 0 (Bs 0))
  let L := (Real.log 2)⁻¹+2
  have hK : 0 < K := by unfold K; positivity
  have hL : 0 < L := by unfold L; positivity
  refine ⟨512*K^2*D*L,by positivity,max (max N₁ N₂) (max N₃ (max N₄ N₅)),?_⟩
  intro F N s hN hF Zh S _ n M hmat hcand a b ha hab hb ξ e ω
  obtain ⟨he,hρ,hR,hτ,hb₀,heρ,hrho,hs,hspace⟩ := h₁ N (by omega) F.E.β hF.env.beta
  have hexp := (h₂ N (by omega)).1
  have hsmall := (h₂ N (by omega)).2
  have hτpad : scTau N ≤ pad/2 := by
    unfold scTau powScale
    push_cast
    simpa only [neg_mul] using h₃ N (by omega)
  have hPF : F.P.Ok := hF.prof.symm ▸ hP
  let i := (M e).1
  let j := (M e).2
  let w := ‖(F.rel s Zh i j F.α).2‖
  have hw : 0 < w := (half_pos hb₀).trans_le (hcand e).2.1
  let μ := F.pairLaw s Zh M e
  have hprob := (h₄ F N s (by omega) hF).2.1
  haveI : IsProbabilityMeasure (F.offLaw N s (Zh i)) := hprob _
  haveI : IsProbabilityMeasure (F.offLaw N s (Zh j)) := hprob _
  letI : IsProbabilityMeasure μ := by unfold μ Pred.pairLaw; infer_instance
  let Jw := F.Jw s Zh (A+1) (F.hor N) i j
  have hJw := candidate_weight_ratio s Zh P Bs T pad Cf cf A hF hτpad hs i j (hcand e)
  have hJw₀ : 0 ≤ Jw := by
    change jStar N*(min 1 w/w) ≤ 2*Jw at hJw
    have hmin : 0 ≤ min 1 w := le_min zero_le_one hw.le
    have hq : 0 ≤ charge N := by unfold charge; positivity
    have hleft : 0 ≤ jStar N*(min 1 w/w) := by unfold jStar; positivity
    linarith
  let E := 2*K*D/scRho N*Jw
  let B := 32*K*charge N
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  let Y := frozenArray Zh M ξ Finset.univ ω e
  let X (x) := F.Xval s Zh (Icc a b) M ξ Finset.univ (Function.update ω e x) e
  obtain ⟨k,hk,hz,hdom⟩ := inverse_square_by_visits (F.E.ε N) (scRho N) he heρ
  let z (l : ℕ) := min (scRho N) (F.E.ε N * (2:ℝ)^l)
  let S₁ := Finset.range (k+1)
  have hzlo (l : ℕ) (hl : l ∈ S₁) : F.E.ε N ≤ z l :=
    (hz l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).1
  have hzpos (l : ℕ) (hl : l ∈ S₁) : 0 < z l := he.trans_le (hzlo l hl)
  let f (l : ℕ) (x : Pos × Pos) := frozenShell F s a b (z l) w K i j (Y x)
  have hYm : Measurable Y := frozen_array_measurable Zh M ξ Finset.univ ω e
  have hX : Measurable X :=
    ((xval_measurable_proof P hP Bs T pad Cf cf F N s hF a b ha hab hb).1 i j).comp hYm
  have hf (l : ℕ) (_ : l ∈ S₁) : Measurable (f l) :=
    (frozen_shell_measurable F s a b (z l) w K i j P Bs T pad Cf cf hF ha hb).comp hYm
  have hfpos (l : ℕ) (_ : l ∈ S₁) (x : Pos × Pos) : 0 ≤ f l x :=
    frozen_shell_nonneg F s a b (z l) w K i j (Y x) hw.le hK.le
  have hcap (l : ℕ) (hl : l ∈ S₁) (x : Pos × Pos) : f l x ≤ B/z l :=
    frozen_shell_cap F s a b (z l) K Zh (freeze M Finset.univ e (glue M ξ (Function.update ω e x)))
      P Bs T pad Cf cf hF hPF i j hexp hsmall hs hspace hrho
      (frozen_array_unit M ξ Finset.univ ω e x) (hcand e).2.1 ha hab hb (hzpos l hl) hK.le
  have hmean (l : ℕ) (hl : l ∈ S₁) : ∫ x, f l x ∂μ ≤ E*z l :=
    frozen_shell_mean F s a b (z l) K D Zh M ξ Finset.univ ω e A P Bs T pad Cf cf hF ha hb
      (hzpos l hl) hK.le hD.le hw
      (h₅ F N s (by omega) hF Zh n M hmat e (hcand e) inferInstance ξ Finset.univ ω a b (z l) ha hb
        ⟨hzlo l hl,min_le_left _ _⟩) hJw
  have hdom' (x : Pos × Pos) : |X x| ≤ ∑ l ∈ S₁, f l x :=
    frozen_work_domination F s a b Zh (freeze M Finset.univ e (glue M ξ (Function.update ω e x)))
      P Bs T pad Cf cf hF hPF i j hexp hsmall hs hspace hrho he heρ
      (frozen_array_unit M ξ Finset.univ ω e x) (hcand e).2.1 ha hb S₁ z hdom
  have hh := frozen_second_of_shells μ S₁ X f z (F.E.ε N) B E he hB hE hX hf hfpos
    (fun l hl => (hz l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).2)
    (fun _ _ => min_le_right _ _) hcap hmean (ae_of_all _ hdom')
  have hcount : (S₁.card:ℝ) ≤ L*logScale N := by
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact hk.trans (mkr_shell_count_log N hF.two F.E.β hF.env.beta)
  change (∫ x, X x^2 ∂μ) ≤ _
  refine hh.trans ?_
  calc
    _ ≤ 8*(L*logScale N)*(B*E) := by gcongr
    _ = _ := by unfold B E; ring

end ChaosF.S6
