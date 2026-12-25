module
public import ChaosF.Section6.Proofs.CurrentImpulseKernel
public import ChaosF.Section7.Proofs.SignedCoarsePointwiseBias

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 ChaosF.S7

/-- Correct the leave-two-out centring at one time. Only the missing
partner's share of the deterministic field is lost. -/
theorem current_leave_two_bias {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (he : 0< F.E.ε N) (hr : 0< rCur L) (her : F.E.ε N≤ rCur L/16)
    (δ : ℝ) (hδ : 0≤δ)
    (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w,0≤ F.hatDens N L.I.a w)
    (hd : ∀ w,|F.hatDens N L.I.a w-F.E.f L.I.a w|≤δ*F.E.f L.I.a w)
    (z : Phase) (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
    let A := ∫ y,currentImpulseKernel F L χ z t y ∂F.hatLaw N L.I.a
    let E₀ := ChaosF.E F.E.f t (F.E.φ t L.I.a z).1
    ‖((N:ℝ)-2) • A-E₀‖≤
      δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1)+
        (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(rCur L+charge N)+2*Cf*charge N := by
  intro A E₀
  have hs : L.I.a∈paddedWindow F.E.T pad := ⟨by linarith [hF.env.data.pad_pos,hF.ok.start,hF.mem.1],by linarith [hF.env.data.pad_pos,hF.ok.stop,hF.mem.2]⟩
  have ht' : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.stop,hL.suffix,ht.2,hF.env.data.pad_pos]⟩
  have htT : t∈Icc 0 F.E.T := ⟨hF.ok.start.trans (hL.start.trans ht.1),ht.2.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
  have hC := hF.env.data.C_pos.le
  let M := δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1)+
    (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(rCur L+charge N)
  have hA := signed_coarse_pointwise_bias L P Bs T pad Cf cf hF hs ht' χ hχ he (rCur L) hr her z δ hδ hm hn hd
  have hA' : ‖A-((N:ℝ)-1)⁻¹ • E₀‖≤ charge N*M := by
    unfold A currentImpulseKernel currentMarkPath E₀ M
    simp_rw [RepulsiveChaos.tpClamp_of_mem htT]
    exact hA
  have hN2 : (2:ℝ)≤ N := by exact_mod_cast hF.two
  have hNpos : 0<(N:ℝ) := by linarith
  have hq : 0≤ charge N := inv_nonneg.mpr hNpos.le
  -- Nonnegativity also follows from the actual norm inequality and q>0.
  have hM' : 0≤ M := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hA') (inv_pos.mpr hNpos)
  have hE : ‖E₀‖≤ Cf := by
    have hh := hF.env.data.field_score_derivatives t ht' ((F.E.φ t L.I.a z).1,0) 0 (by omega)
    simp only [norm_iteratedFDeriv_zero] at hh
    change ‖ChaosF.E F.E.f t (F.E.φ t L.I.a z).1‖≤Cf
    linarith [norm_nonneg (score F.E.f t ((F.E.φ t L.I.a z).1,0))]
  have heq : ((N:ℝ)-2) • A-E₀=
      ((N:ℝ)-2) • (A-((N:ℝ)-1)⁻¹ • E₀)-((N:ℝ)-1)⁻¹ • E₀ := by
    rw [smul_sub,smul_smul]
    have h : ((N:ℝ)-2)*((N:ℝ)-1)⁻¹+((N:ℝ)-1)⁻¹=1 := by
      field_simp [show (N:ℝ)-1≠0 by linarith]; ring
    rw [sub_sub,←add_smul,h,one_smul]
  rw [heq]
  calc
    _ ≤ ‖((N:ℝ)-2) • (A-((N:ℝ)-1)⁻¹ • E₀)‖+‖((N:ℝ)-1)⁻¹ • E₀‖ := norm_sub_le _ _
    _ ≤ ((N:ℝ)-2)*(charge N*M)+((N:ℝ)-1)⁻¹*Cf := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith : 0≤(N:ℝ)-2),
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0≤(N:ℝ)-1))]
      exact add_le_add (mul_le_mul_of_nonneg_left hA' (by linarith)) (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr (by linarith : 0≤(N:ℝ)-1)))
    _ ≤ M+2*Cf*charge N := by
      have hNq : (N:ℝ)*charge N=1 := mul_inv_cancel₀ hNpos.ne'
      have h1 : ((N:ℝ)-2)*charge N≤1 := by nlinarith only [hNq,hq]
      have h2 : ((N:ℝ)-1)⁻¹≤2*charge N := by
        change ((N:ℝ)-1)⁻¹≤2*(N:ℝ)⁻¹
        rw [←div_eq_mul_inv]
        exact (le_div_iff₀ hNpos).2 (by
          rw [mul_comm,←div_eq_mul_inv]
          exact (div_le_iff₀ (by linarith : 0<(N:ℝ)-1)).2 (by linarith))
      nlinarith only [mul_le_mul_of_nonneg_right h1 hM',mul_le_mul_of_nonneg_right h2 hC]
    _ = _ := rfl

end ChaosF.Proofs
