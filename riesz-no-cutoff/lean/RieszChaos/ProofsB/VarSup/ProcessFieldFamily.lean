module

public import RieszChaos.ProofsB.VarSup.ProcessAdjointCurve
public import RieszChaos.ProofsB.VarSup.ProcessFieldCenter
public import RieszChaos.ProofsB.VarSup.ProcessFieldEnvelope
public import RieszChaos.ProofsB.VarSup.ProcessWeight

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- The differentiated adjoint kernels form a centered field family, with
the same uniform moment bound for their time increments. -/
theorem varSup_field_family {α T : ℝ} {f : ℝ → Phase → ℝ}
    {hf : BaseProfile α T f} {P : VarSupExperiment hf} {φ : ProcessTest f T}
    {ψ : AdjointRepresentative P.D φ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (A : VarSupAdjointCurve P ψ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Ioo (0 : ℝ) T,
      VarSupFieldFamily (vlasovMeasure f s) T (varSupFieldH A s) L := by
  obtain ⟨E, hE, hbE⟩ := hf.field_boundedLipschitz.bounded
  obtain ⟨M, hM, hw⟩ :=
    varSup_pair_weight hα hα2 hf P.D (show 0 ≤ E + 1 from add_nonneg hE zero_le_one)
  refine ⟨A.B * M, mul_nonneg A.nonneg hM, fun s hs => ?_⟩
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1.le, by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure P.D.frame hs'
  let K := linearisedForceKernel α f s
  let w (x y : Phase) := ‖rieszKernel α (position x - position y)‖ + (E + 1)
  have hpairWeight : VarSupPairWeight μ w M := hw s hs'
  have hforce (x y : Phase) :
      ‖K x y‖ ≤ ‖rieszKernel α (position x - position y)‖ + E :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hbE s hs' x))
  have hmk (g : Phase → Pos →L[ℝ] ℝ) (c : Phase → ℝ)
      (hg : Measurable g) (hc : Measurable c) {B : ℝ} (hB : 0 ≤ B)
      (hgb : ∀ x, ‖g x‖ ≤ B) (hcb : ∀ y, |c y| ≤ B)
      (hp : ∀ y, c y = -(∫ x, g x (K x y) ∂μ)) :
      VarSupFieldPair μ (fun x y => g x (K x y) + c y) (B * M) := by
    obtain ⟨hm, hfirst, hsecond⟩ := varSup_field_center hα hf hs' g c hg hc hB hgb hp
    refine varSup_field_majorant hM hB hpairWeight hm hfirst hsecond fun x y => ?_
    calc
      |g x (K x y) + c y| ≤ |g x (K x y)| + |c y| := abs_add_le _ _
      _ ≤ B * (‖rieszKernel α (position x - position y)‖ + E) + B := by
        apply add_le_add _ (hcb y)
        rw [← Real.norm_eq_abs]
        exact ((g x).le_opNorm _).trans
          (mul_le_mul (hgb x) (hforce x y) (norm_nonneg _) hB)
      _ = B * w x y := by dsimp [w]; ring
  have hzero : (0 : ℝ) ∈ processTimeInterval T := ⟨le_rfl, hf.hT.le⟩
  refine ⟨?_, ?_, varSup_field_H_cont A hs⟩
  · exact hmk (A.g 0 s) (A.c 0 s) (A.meas s hs 0 hzero).1 (A.meas s hs 0 hzero).2
      A.nonneg (fun x => (A.bound s hs 0 hzero x).1) (fun y => (A.bound s hs 0 hzero y).2)
      (A.projection s hs 0 hzero)
  · intro u hu v hv
    have huMeas := A.meas s hs u hu
    have hvMeas := A.meas s hs v hv
    let g (x : Phase) := A.g u s x - A.g v s x
    let c (y : Phase) := A.c u s y - A.c v s y
    have hp (y : Phase) : c y = -(∫ x, g x (K x y) ∂μ) := by
      have hIU := varSup_field_proj_int hα hf hs' (A.g u s) huMeas.1 A.nonneg
        (fun x => (A.bound s hs u hu x).1) y
      have hIV := varSup_field_proj_int hα hf hs' (A.g v s) hvMeas.1 A.nonneg
        (fun x => (A.bound s hs v hv x).1) y
      have hEq (x : Phase) : g x (K x y) = A.g u s x (K x y) - A.g v s x (K x y) :=
        rfl
      unfold c
      simp_rw [hEq]
      rw [integral_sub hIU hIV, A.projection s hs u hu y, A.projection s hs v hv y]
      ring
    have hK : (fun x y => varSupFieldH A s u x y - varSupFieldH A s v x y) =
        fun x y => g x (K x y) + c y := by
      funext x y
      change (A.g u s x (K x y) + A.c u s y) - (A.g v s x (K x y) + A.c v s y) =
        (A.g u s x (K x y) - A.g v s x (K x y)) + (A.c u s y - A.c v s y)
      ring
    rw [hK, show (A.B * M) * dist u v = (A.B * dist u v) * M by ring]
    exact hmk g c (huMeas.1.sub hvMeas.1) (huMeas.2.sub hvMeas.2)
      (mul_nonneg A.nonneg dist_nonneg) (fun x => (A.lip s hs u hu v hv x).1)
      (fun y => (A.lip s hs u hu v hv y).2) hp

end RieszChaos.ProofsB
