module
public import ChaosF.Section7.Proofs.SignedActualFarEvent
public import ChaosF.Section7.Proofs.SignedFarRates
public import ChaosF.Section5.Proofs.AvgScaleArithmetic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- The literal far impulse is uniformly of the required impulse
scale at the frozen splitting radius and likelihood confidence. -/
theorem signed_outer_far_good (a K Cf cf : ℝ) (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (F : Pred) (L : Restart (n+1)),
      N₀ ≤ n+1 → ∀ (P : Prof) (Bs : ℕ → ℝ) (T pad : ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf (n+1)) {Λ : ℝ},
      L.Ok F Λ → L.Outer → L.I.a∈paddedWindow F.E.T pad →
      L.I.b∈paddedWindow F.E.T pad → 0 < F.E.ε (n+1) →
      ∀ χ : ℝ → ℝ, RepulsiveChaos.RadialCutoff χ →
      ∀ μ : Measure Phase, ∀ [IsProbabilityMeasure μ],
      μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a →
      let Y := signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε (n+1)) (((n+1:ℕ):ℝ)^(-0.09:ℝ)))
      ∃ G : Set (Config (n+1)), SampleGood a 1 (Measure.pi fun _ : Fin (n+1) => μ) G ∧
      ∀ Z∈G, ∀ i, ‖∑ j∈Finset.univ.erase i, (Y (Z i) (Z j)-∫ y, Y (Z i) y ∂μ)‖ ≤ C*L.sq := by
  let D := K*RepulsiveChaos.rhoBound Cf cf*(12*RepulsiveChaos.ballVol)
  let C := 1+Real.sqrt 3*(Real.sqrt (8*D*(a+1))+(64/3)*(a+1))
  have hC : 0 < C := by
    have ha' : 0 < a+1 := by linarith
    unfold C
    positivity
  obtain ⟨N₀,hN₀⟩ := avg_log_absorb
  refine ⟨C,hC,N₀,?_⟩
  intro n F L hLarge P Bs T pad h Λ hL hOuter hLa hLb hε χ hχ μ hprob hμ
  let N := n+1
  let x : ℝ := N
  let y := x^(-0.09:ℝ)
  let p := likelihoodScale N
  let q := charge N
  let t := (a+1)*p
  have hx1 : 1 ≤ x := by
    change (1:ℝ) ≤ ((n+1:ℕ):ℝ)
    exact_mod_cast (show 1 ≤ n+1 by omega)
  have hx0 : 0 < x := by linarith
  have hy : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hq : 0 < q := by unfold q charge; positivity
  have hp : 0 ≤ p := by unfold p likelihoodScale; positivity
  have hh : 0 < L.I.h := by rw [hOuter.1]; unfold sch1 powScale; positivity
  have hD : 0 ≤ D := by
    unfold D
    have := RepulsiveChaos.rhoBound_nonneg (cd:=cf) h.env.data.C_pos.le
    have : 0 ≤ RepulsiveChaos.ballVol := measureReal_nonneg
    positivity
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨G,hG,hGp,hGt⟩ := signed_actual_far_event L χ hχ P Bs T pad Cf cf h hL hLa hLb
    hε hh y hy μ K hK hμ t ht
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · have hpLog := (hN₀ N hLarge h.two).2
    have hlog : logScale N = Real.log (2*x) := rfl
    have hL0 : (1/2:ℝ) ≤ logScale N := by
      rw [hlog]
      linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2≤2*x by linarith)]
    have hlog6 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
    have hlogN : Real.log (12*x) ≤ p := by
      rw [show 12*x = 6*(2*x) by ring,Real.log_mul (by norm_num) (by positivity),← hlog]
      exact (by linarith : Real.log 6+logScale N ≤ 28*logScale N).trans hpLog
    have he : 12*x ≤ Real.exp p := by
      have hf := Real.exp_le_exp.mpr hlogN
      rwa [Real.exp_log (by positivity)] at hf
    have hprob' : 12*x*Real.exp (-t) ≤ Real.exp (-a*p) := by
      refine (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans_eq ?_
      rw [←Real.exp_add]
      congr 1
      unfold t
      ring
    refine hGp.trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←ENNReal.ofReal_natCast,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    apply ENNReal.ofReal_le_ofReal
    change 2*(((n+1:ℕ):ℝ)*(6*Real.exp (-t))) ≤ 1*Real.exp (-a*p)
    convert hprob' using 1 <;> (try unfold x N) <;> ring
  · intro Z hZ i
    refine (hGt Z hZ i).le.trans ?_
    have hs := signed_far_rate_margins L hOuter (by omega)
    have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
    have hσ : Real.sqrt (p*q*L.I.h^2/y) ≤ L.sq :=
      hs.1.trans (mul_le_of_le_one_right hsq
        (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)))
    have hlin : p*q*L.I.h/y^2 ≤ L.sq :=
      hs.2.trans (mul_le_of_le_one_right hsq
        (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)))
    have hVeq : K*q^2*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol*(y/4)⁻¹))*L.I.h^2 =
        D*q^2*L.I.h^2/y := by unfold D; field_simp [hy.ne']; ring
    have hNq : x*q=1 := by unfold x q charge N; exact mul_inv_cancel₀ (by positivity : (0:ℝ) < (n+1:ℕ)).ne'
    have hVle : 2*((n:ℝ)*(4*(D*q^2*L.I.h^2/y)))*t ≤ (8*D*(a+1))*(p*q*L.I.h^2/y) := by
      have hn : (n:ℝ) ≤ x := by unfold x N; exact_mod_cast Nat.le_succ n
      have h0 : 0 ≤ D*q^2*L.I.h^2/y := by positivity
      calc
        _ ≤ 2*(x*(4*(D*q^2*L.I.h^2/y)))*t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity))
            (by norm_num)) ht
        _ = _ := by
          unfold t
          calc
            _ = (x*q)*((8*D*(a+1))*(p*q*L.I.h^2/y)) := by ring
            _ = _ := by rw [hNq,one_mul]
    have hσ' : Real.sqrt (2*((n:ℝ)*(4*(D*q^2*L.I.h^2/y)))*t) ≤
        Real.sqrt (8*D*(a+1))*L.sq := by
      refine (Real.sqrt_le_sqrt hVle).trans ?_
      rw [Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left hσ (Real.sqrt_nonneg _)
    change xt_thr n (4*(K*q^2*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol*(y/4)⁻¹))*L.I.h^2))
      (2*(16*q*L.I.h/y^2)) t ≤ C*L.sq
    unfold xt_thr
    rw [hVeq,show 2/3*(2*(16*q*L.I.h/y^2))*t=(64/3)*(a+1)*(p*q*L.I.h/y^2) by unfold t; ring]
    have hlin' := mul_le_mul_of_nonneg_left hlin (show 0≤(64/3)*(a+1) by positivity)
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hσ' hlin') (Real.sqrt_nonneg 3)
    unfold C
    nlinarith

end ChaosF.S7
