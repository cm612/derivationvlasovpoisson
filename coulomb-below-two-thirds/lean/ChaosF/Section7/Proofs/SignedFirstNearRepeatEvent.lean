module

public import ChaosF.Section7.Proofs.SignedFirstRepeatedMoment
public import ChaosF.Section7.Proofs.SignedFirstRepeatedUnion
public import ChaosF.Section7.Proofs.SignedRepeatedMomentReal

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Common event for all four actual repeated-source tests in the
first weighted-impulse row. No retained list has to be fixed in advance. -/
theorem signed_first_near_repeat_event {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ δ : ℝ} (hL : L.Ok F Λ) (hΛ : 0 ≤ Λ)
    (hpad : scTau N ≤ pad/2) (hA : 0 < A) (ha : L.I.a∈paddedWindow F.E.T pad)
    (hW : Icc L.I.a (L.T'+δ) ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*(L.T'+δ-L.I.a)^2 ≤ 1/4)
    (hτsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (hδ : 0 < δ) (hδR : 2*(logScale N^2+Cf*(L.T'+δ-L.I.a))*δ ≤ A*scRf N)
    (he : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (b : ℝ) (hb : 2*rr L ≤ b) (k : ℕ) (hk : b/rr L ≤ (2:ℝ)^k)
    (hR : 0 < scRf N) (hR₁ : scRf N ≤ 1) (l : ℕ) (hl : 1/scRf N ≤ (2:ℝ)^l)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (cap : ℝ) (hcap : 0 ≤ cap) (n : ℕ) (hn : 1 ≤ n) :
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let J := fun x y => ENNReal.ofReal (signedSuffixVisitKernel F L A x y)
    let H := fun x y => ENNReal.ofReal (signedSuffixH F L x y)
    let X := fun x y => ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x y‖)
    let j := ENNReal.ofReal (signedEdgeCost N A K Cf cf .visit)
    let h := ENNReal.ofReal (signedEdgeCost N A K Cf cf .suffix)
    let q := charge N
    let τ := scTau N
    let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
    let PV := ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal
      ((100*q)*(2*(A*scRf N)/δ)*C*(2*(A*scRf N))^2)
    let PH := ENNReal.ofReal (q*τ)*volume (Icc L.I.b L.T') *
      (((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (100*q*K*coarseMassK Cf cf*b)*volume (Icc L.I.a L.I.b)) +
      ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C)
    let r := (![0,0,2,2] : Fin 4 → Fin 3)
    let s := (![1,2,1,0] : Fin 4 → Fin 3)
    let g := fun i (z : Fin 3 → Phase) => min cap ‖signedKernelImpulse F L B (z (r i)) (z (s i))‖
    let M := (![PV*h, PH*j, PV*h, j*PH] : Fin 4 → ℝ≥0∞)
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ Q : Set (Config N), MeasurableSet Q ∧ ν Qᶜ ≤ 4*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈Q, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      ∀ w : (Fin 3 → Fin N) → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1) → ∀ i,
      (∑ t : Fin 3 → Fin N, if Function.Injective t then
        w t*(signedVisitRow (F:=F) L A Z S (t 0) (t 1) *
          signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2))*g i (Z ∘ t) else 0) ≤
        2*Real.exp 1*((N:ℝ)^3*(M i).toReal)+2*(n:ℝ)*3*(3*Λ^2*cap) := by
  classical
  let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
  let J := fun x y => ENNReal.ofReal (signedSuffixVisitKernel F L A x y)
  let H := fun x y => ENNReal.ofReal (signedSuffixH F L x y)
  let X := fun x y => ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x y‖)
  let j := ENNReal.ofReal (signedEdgeCost N A K Cf cf .visit)
  let h' := ENNReal.ofReal (signedEdgeCost N A K Cf cf .suffix)
  let q := charge N
  let τ := scTau N
  let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
  let PV := ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal
    ((100*q)*(2*(A*scRf N)/δ)*C*(2*(A*scRf N))^2)
  let PH := ENNReal.ofReal (q*τ)*volume (Icc L.I.b L.T') *
    (((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (100*q*K*coarseMassK Cf cf*b)*volume (Icc L.I.a L.I.b)) +
    ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C)
  let r := (![0,0,2,2] : Fin 4 → Fin 3)
  let s := (![1,2,1,0] : Fin 4 → Fin 3)
  let g := fun i (z : Fin 3 → Phase) => min cap ‖signedKernelImpulse F L B (z (r i)) (z (s i))‖
  let M := (![PV*h', PH*j, PV*h', j*PH] : Fin 4 → ℝ≥0∞)
  have hW' : Icc L.I.a L.T' ⊆ paddedWindow F.E.T pad :=
    (Icc_subset_Icc le_rfl (by linarith : L.T'≤L.T'+δ)).trans hW
  have hWb := (Icc_subset_Icc le_rfl hL.suffix).trans hW'
  have hWc := (Icc_subset_Icc hL.order le_rfl).trans hW'
  have hBm : Measurable B := (xt_out_meas hχ h.env.cut he (rr L)).sub (xt_out_meas hχ h.env.cut he b)
  have hIm := signed_kernel_impulse_meas (F:=F) L h.env.flow ha hWb hL.order B hBm
  have hg (i) : Measurable (g i) := by
    unfold g
    have hm : Measurable (fun Z : Fin 3 → Phase => signedKernelImpulse F L B (Z (r i)) (Z (s i))) := by
      change Measurable (Function.uncurry (signedKernelImpulse F L B) ∘
        fun Z : Fin 3 → Phase => (Z (r i),Z (s i)))
      exact hIm.comp ((measurable_pi_apply (r i)).prodMk (measurable_pi_apply (s i)))
    exact measurable_const.min hm.norm
  have hgC (i z) : 0 ≤ g i z ∧ g i z ≤ cap := ⟨le_min hcap (norm_nonneg _),min_le_left _ _⟩
  have hJ0 (x y) : 0 ≤ signedSuffixVisitKernel F L A x y ∧ signedSuffixVisitKernel F L A x y ≤ 1 := by
    unfold signedSuffixVisitKernel
    split_ifs <;> norm_num
  have hH0 (x y) : 0 ≤ signedSuffixH F L x y ∧ signedSuffixH F L x y ≤ 1 :=
    ⟨signed_suffixH_nonneg _ _ _ _,min_le_left _ _⟩
  have hBm' : ∀ i, M i ≠ ∞ := by
    have hPV : PV ≠ ∞ := by unfold PV; finiteness
    have hPH : PH ≠ ∞ := by unfold PH; finiteness
    intro i
    fin_cases i <;> dsimp [M] <;> finiteness
  have hM' := signed_first_repeated_moment L χ hχ P Bs T pad Cf cf A h hL hpad hA ha hW hsmall
    hτsmall hscale hδ hδR he hh hd b hb k hk hR hR₁ l hl μ K hK hμ cap hcap
  have hJm := ENNReal.measurable_ofReal.comp (signed_suffix_visit_kernel_meas L A pad h.env.flow ha hL.suffix hWc)
  have hHm := ENNReal.measurable_ofReal.comp (signed_suffixH_meas L P Bs T pad Cf cf h hpad (signed_suffix_subset hL))
  have hXm : Measurable (Function.uncurry X) :=
    ENNReal.measurable_ofReal.comp ((measurable_const (a:=cap)).min hIm.norm)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := signed_first_repeated_labels μ J H X hJm hHm hXm
    (PV*h') (PH*j) (PV*h') (j*PH) hM'.1 hM'.2.1 hM'.2.2.1 hM'.2.2.2
  have hM (i : Fin 4) : (∫⁻ z : Fin 3 → Phase, J (z 0) (z 1)*H (z 0) (z 2)*
      X (z (r i)) (z (s i)) ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ M i := by
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  have hJr := signed_suffix_visit_kernel_meas L A pad h.env.flow ha hL.suffix hWc
  have hHr := signed_suffixH_meas L P Bs T pad Cf cf h hpad (signed_suffix_subset hL)
  have hJa : Measurable (fun z : Fin 3 → Phase => signedSuffixVisitKernel F L A (z 0) (z 1)) := by
    change Measurable (Function.uncurry (signedSuffixVisitKernel F L A) ∘
      fun z : Fin 3 → Phase => (z 0,z 1))
    exact hJr.comp ((measurable_pi_apply (0:Fin 3)).prodMk (measurable_pi_apply (1:Fin 3)))
  have hHa : Measurable (fun z : Fin 3 → Phase => signedSuffixH F L (z 0) (z 2)) := by
    change Measurable (Function.uncurry (signedSuffixH F L) ∘
      fun z : Fin 3 → Phase => (z 0,z 2))
    exact hHr.comp ((measurable_pi_apply (0:Fin 3)).prodMk (measurable_pi_apply (2:Fin 3)))
  have hmean (i : Fin 4) : (∫ z : Fin 3 → Phase,
      signedSuffixVisitKernel F L A (z 0) (z 1)*signedSuffixH F L (z 0) (z 2)*g i z
      ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ (M i).toReal := by
    refine signed_repeated_moment_real _ _ ((hJa.mul hHa).mul (hg i)) cap hcap ?_ _ (hBm' i) ?_
    · intro z
      exact ⟨mul_nonneg (mul_nonneg (hJ0 _ _).1 (hH0 _ _).1) (hgC i z).1,
        (mul_le_of_le_one_left (hgC i z).1
          ((mul_le_of_le_one_left (hH0 _ _).1 (hJ0 _ _).2).trans (hH0 _ _).2)).trans (hgC i z).2⟩
    · refine (le_of_eq (lintegral_congr fun z => ?_)).trans (hM i)
      change ENNReal.ofReal (signedSuffixVisitKernel F L A (z 0) (z 1) *
        signedSuffixH F L (z 0) (z 2)*g i z) = _
      rw [ENNReal.ofReal_mul (mul_nonneg (hJ0 _ _).1 (hH0 _ _).1),ENNReal.ofReal_mul (hJ0 _ _).1]
  exact signed_first_repeated_union L P Bs T pad Cf cf A Λ h hL hpad hA.le hΛ ha hWc μ n hn g hg cap (fun i => (M i).toReal) hcap
      (fun _ => ENNReal.toReal_nonneg) hgC hmean

end ChaosF.S7
