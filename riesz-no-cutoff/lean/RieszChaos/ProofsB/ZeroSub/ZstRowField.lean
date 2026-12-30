module

public import RieszChaos.ProofsB.ZeroSub.ZstCenter
public import RieszChaos.ProofsB.ZeroSub.ZstCurve
public import RieszChaos.ProofsB.VarSup.ProcessFieldEnvelope
public import RieszChaos.ProofsB.VarSup.ProcessFieldMajorant

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {D : LinearisedData α T f}
    {φ : ProcessTest f T} {ψ : AdjointRepresentative D φ}

noncomputable def zstRowProjection (A : ZstAdjointCurve D ψ) (ρ : ℝ → Phase → ℝ)
    (s t : ℝ) (y : Phase) : ℝ :=
  -(∫ x, A.g t s x (linearisedForceKernel α ρ s x y) ∂vlasovMeasure ρ s)

theorem zst_row_field (hT : 0 < T) (A : ZstAdjointCurve D ψ) (ρ : ℝ → Phase → ℝ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) [IsProbabilityMeasure (vlasovMeasure ρ s)]
    {C E M : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hm : Measurable (rieszField α ρ s))
    (hb : ∀ x, ‖rieszField α ρ s x‖ ≤ E)
    (hcol : ∀ y,
      Integrable (fun x => ‖linearisedForceKernel α ρ s x y‖) (vlasovMeasure ρ s) ∧
      (∫ x, ‖linearisedForceKernel α ρ s x y‖ ∂vlasovMeasure ρ s) ≤ C)
    (hrow : ∀ x, Integrable (linearisedForceKernel α ρ s x) (vlasovMeasure ρ s) ∧
      (∫ y, linearisedForceKernel α ρ s x y ∂vlasovMeasure ρ s) = 0)
    (hweight : VarSupPairWeight (vlasovMeasure ρ s)
      (fun x y => ‖rieszKernel α (position x - position y)‖ + (E + C)) M) :
    let J (t : ℝ) (x y : Phase) := A.g t s x (linearisedForceKernel α ρ s x y) +
      zstRowProjection A ρ s t y
    (∀ t ∈ processTimeInterval T, ∀ y, |zstRowProjection A ρ s t y| ≤ A.B * C) ∧
      VarSupFieldFamily (vlasovMeasure ρ s) T J (A.B * M) := by
  intro J
  let μ := vlasovMeasure ρ s
  let K := linearisedForceKernel α ρ s
  have hK : Measurable (Function.uncurry K) :=
    ((Proofs.pr_rieszKernel_measurable α).comp (measurable_fst.fst.sub measurable_snd.fst)).sub
      (hm.comp measurable_fst.fst)
  have happly (F G : Pos →L[ℝ] ℝ) (z : Pos) : (F - G) z = F z - G z := rfl
  have hforce (x y : Phase) : ‖K x y‖ ≤ ‖rieszKernel α (position x - position y)‖ + E :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hb _))
  have hmk (g : Phase → Pos →L[ℝ] ℝ) (hg : Measurable g) {B : ℝ}
      (hB : 0 ≤ B) (hgb : ∀ x, ‖g x‖ ≤ B) :
      let d (y : Phase) := -(∫ x, g x (K x y) ∂μ)
      (∀ y, |d y| ≤ B * C) ∧ VarSupFieldPair μ (fun x y => g x (K x y) + d y) (B * M) := by
    intro d
    obtain ⟨_, hdb, hjm, hj₁, hj₂⟩ :=
      zst_field_center μ K hK g hg hB hgb hcol (fun x => (hrow x).1) (fun x => (hrow x).2)
    refine ⟨hdb, varSup_field_majorant hM hB hweight hjm hj₁ hj₂ fun x y => ?_⟩
    calc
      _ ≤ |g x (K x y)| + |d y| := abs_add_le _ _
      _ ≤ B * (‖rieszKernel α (position x - position y)‖ + E) + B * C := by
        apply add_le_add _ (hdb y)
        rw [← Real.norm_eq_abs]
        exact ((g x).le_opNorm _).trans (mul_le_mul (hgb x) (hforce x y) (norm_nonneg _) hB)
      _ = _ := by ring
  have hm₀ (t : ℝ) (ht : t ∈ processTimeInterval T) :=
    hmk (A.g t s) (A.meas s hs t ht).1 A.nonneg (fun x => (A.bound s hs t ht x).1)
  have hinc (u : ℝ) (hu : u ∈ processTimeInterval T) (v : ℝ) (hv : v ∈ processTimeInterval T) :
      let g (x : Phase) := A.g u s x - A.g v s x
      let d (y : Phase) := -(∫ x, g x (K x y) ∂μ)
      (∀ y, zstRowProjection A ρ s u y - zstRowProjection A ρ s v y = d y) ∧
        (∀ y, |d y| ≤ (A.B * dist u v) * C) ∧
        VarSupFieldPair μ (fun x y => g x (K x y) + d y) ((A.B * dist u v) * M) := by
    intro g d
    refine ⟨?_, hmk g ((A.meas s hs u hu).1.sub (A.meas s hs v hv).1)
      (mul_nonneg A.nonneg dist_nonneg) (fun x => (A.lip s hs u hu v hv x).1)⟩
    intro y
    have hi (t : ℝ) (ht : t ∈ processTimeInterval T) :
        Integrable (fun x => A.g t s x (K x y)) μ := by
      have heval : Continuous (fun q : (Pos →L[ℝ] ℝ) × Pos => q.1 q.2) :=
        continuous_fst.clm_apply continuous_snd
      refine ((hcol y).1.const_mul A.B).mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (heval.measurable.comp ((A.meas s hs t ht).1.prodMk
          (hK.of_uncurry_right (y := y)))).aestronglyMeasurable
      · exact ((A.g t s x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (A.bound s hs t ht x).1 (norm_nonneg _))
    unfold zstRowProjection d g
    simp only [happly]
    rw [integral_sub (hi u hu) (hi v hv)]
    ring
  have hzero : (0 : ℝ) ∈ processTimeInterval T := ⟨le_rfl, hT.le⟩
  refine ⟨fun t ht => (hm₀ t ht).1, (hm₀ 0 hzero).2, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨hi, _, hp⟩ := hinc u hu v hv
    have he : (fun x y => J u x y - J v x y) =
        fun x y => (A.g u s x - A.g v s x) (K x y) -
          (∫ z, (A.g u s z - A.g v s z) (K z y) ∂μ) := by
      funext x y
      change A.g u s x (K x y) + zstRowProjection A ρ s u y -
        (A.g v s x (K x y) + zstRowProjection A ρ s v y) = _
      rw [happly]
      have hi' : zstRowProjection A ρ s u y - zstRowProjection A ρ s v y =
          -(∫ z, (A.g u s z - A.g v s z) (K z y) ∂μ) := hi y
      linarith only [hi']
    rw [he, show A.B * M * dist u v = A.B * dist u v * M by ring]
    exact hp
  · intro x y
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨A.B * (‖K x y‖ + C),
      mul_nonneg A.nonneg (add_nonneg (norm_nonneg _) hC)⟩) ?_).continuousOn
    intro u hu v hv
    obtain ⟨he, hb', _⟩ := hinc u hu v hv
    change |J u x y - J v x y| ≤ _
    have hΔ : J u x y - J v x y = (A.g u s x - A.g v s x) (K x y) +
        (zstRowProjection A ρ s u y - zstRowProjection A ρ s v y) := by
      simp only [J, happly]
      ring
    rw [hΔ]
    have hgΔ : |(A.g u s x - A.g v s x) (K x y)| ≤ (A.B * dist u v) * ‖K x y‖ := by
      rw [← Real.norm_eq_abs]
      exact ((A.g u s x - A.g v s x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (A.lip s hs u hu v hv x).1 (norm_nonneg _))
    have hdΔ : |zstRowProjection A ρ s u y - zstRowProjection A ρ s v y| ≤
        (A.B * dist u v) * C := by
      rw [he y]
      exact hb' y
    calc
      _ ≤ |(A.g u s x - A.g v s x) (K x y)| +
          |zstRowProjection A ρ s u y - zstRowProjection A ρ s v y| := abs_add_le _ _
      _ ≤ (A.B * dist u v) * ‖K x y‖ + (A.B * dist u v) * C := add_le_add hgΔ hdΔ
      _ = _ := by
        change (A.B * dist u v) * ‖K x y‖ + (A.B * dist u v) * C =
          (A.B * (‖K x y‖ + C)) * dist u v
        ring

#print axioms zstRowProjection
#print axioms zst_row_field

end RieszChaos.ProofsB
