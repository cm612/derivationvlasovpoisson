module

public import ChaosF.Section7.Proofs.HatTestsPairConditional
public import ChaosF.Section7.Proofs.CurShiftDensityBounds

/-! # A free augmented mark under the exact hatted and offset laws -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7
open scoped ENNReal

set_option maxHeartbeats 600000 in
theorem hat_tests_pair_law (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ N₀ : ℕ, ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hN : N₀ ≤ N) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (Z₀ : Config N) (i j : Fin N) (hij : i ≠ j) (ξ : Fin N → Pos)
      (r : ℝ) (hr : 0 < r) (hrR : 2*r ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (hτpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/4)
      (U : ℝ) (hU : scBf N/4 ≤ U) (hsize : 20*scRf N ≤ scTau N*(5*U))
      (mask : Set Phase),
      let Zh := fun w => Function.update Z₀ i w
      let Q := fun w => ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult L.I.a (shift (Zh w) η) i j ≠ 0
      (∀ w ∈ mask, Q w →
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a (Zh w) (Icc L.I.b L.T') i k+F.Bw L.I.a (Zh w) (Icc L.I.b L.T') j k)) ≤ 1/4) →
      (∀ w ∈ mask, scBf N/4 ≤ spd F L false (Zh w) i j → Q w → ∀ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
          ‖Qhat F L χ (Zh w) (shift (Zh w) η) i j t‖ ≤ scRf N/2 ∧
          ‖deriv (Qhat F L χ (Zh w) (shift (Zh w) η) i j) t‖ ≤ spd F L false (Zh w) i j) →
      ∀ (price : ℝ), 0 ≤ price →
      let M : Fin 1 → Fin N × Fin N := fun _ => (i,j)
      let Z := fun w ω => shift (Zh w) (glue M ξ ω)
      let E := fun w => {ω | w ∈ mask ∧ spd F L false (Z w ω) i j ≤ 2*U ∧
        Fine F L false (Z w ω) (fun i j t => ypos F L false (Z w ω) i j t +
          if F.mult L.I.a (Z w ω) i j = 0 then 0 else Qhat F L χ (Zh w) (Z w ω) i j t)
          1 r (Icc L.I.b L.T') i j}
      let C := 1024*B*(volume (ball (0:Pos) 1)).toReal*1001
      let D := 216*A*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*20^2*5^4
      ∫⁻ w, ENNReal.ofReal price *
          (Measure.pi fun _ : Fin 1 => (F.offLaw N L.I.a w).prod (F.offLaw N L.I.a (Z₀ j))) (E w) ∂F.hatLaw N L.I.a ≤
        ENNReal.ofReal (D*C*(scTau N*r^2*U^4)*price) := by
  obtain ⟨K,hK,H⟩ := hat_tests_pair_conditional Cf hCf
  obtain ⟨B,A,hB,hA,N₀,hden⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  refine ⟨K,hK,A,B,hA,hB,N₀,?_⟩
  intro F N L χ hN h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Z₀ i j hij ξ r hr hrR hd hs hRbf hτpad hτsmall U hU hsize mask Zh Q hrow hQ price hprice
  obtain ⟨hhat,hprob,_,hμ,hgB,hu,_⟩ := hden F N L.I.a hN h
  letI := hhat
  let g := fun w (x : Pos) => ENNReal.ofReal (F.offDens N L.I.a w x)
  have hg (w : Phase) : Measurable (g w) :=
    (cur_offdens_meas L.I.a P hP Bs T pad Cf cf h).comp (measurable_const.prodMk measurable_id)
  exact H L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Z₀ i j hij ξ r hr hrR hd hs hRbf hτpad hτsmall U hU hsize
    (F.hatLaw N L.I.a) A hA.le hμ mask hrow hQ g hg hprob
    (fun _ => F.offLaw N L.I.a (Z₀ j)) (fun _ => hprob _) B hB.le hgB hu price hprice

end ChaosF.Proofs
