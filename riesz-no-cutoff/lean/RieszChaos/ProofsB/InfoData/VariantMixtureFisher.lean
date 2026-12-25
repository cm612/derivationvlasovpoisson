module
public import RieszChaos.ProofsB.InfoGram.FixedMixtureScore
public import RieszChaos.ProofsB.InfoGram.MixtureEntry
public import RieszChaos.ProofsB.InfoData.VariantPosteriorDensity

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

/-- Actual N-dependent mixture changes each exact Fisher entry by
at most two mixture fractions times the squared parameter-score cap. -/
theorem w1_variant_mixture_fisher_entry {ell : ℕ} {a δ B : ℝ}
    (ha : 0<a) (hδ : 0≤δ) (hδ' : δ≤1) (hB : 0≤B)
    (g : ParameterSpace ell→Phase→ℝ) (W : Phase→ℝ)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (hf : ∀ z,0<g η z) (hW : ∀ z,0<W z) (hfi : Integrable (g η)) (hWi : Integrable W)
    (hf1 : ∫ z,g η z=1) (hW1 : ∫ z,W z=1)
    (hDiff : ∀ z,DifferentiableWithinAt ℝ (fun ξ=>g ξ z) (doubledParameterBox a ell) η)
    (hscore : ∀ i z,|fisherScore g a η z i|≤B)
    (hgi : fisherEntryIntegrable g a)
    (hqi : fisherEntryIntegrable (fun ξ z=>(1-δ)*g ξ z+δ*W z) a) :
    ∀ i j,|fisherMatrix g a η i j-
       fisherMatrix (fun ξ z=>(1-δ)*g ξ z+δ*W z) a η i j|≤2*δ*B^2 := by
  intro i j
  let q := fun ξ z=>(1-δ)*g ξ z+δ*W z
  let w (z : Phase) := (1-δ)*g η z/q η z
  have hq (z : Phase) : 0<q η z := by
    unfold q
    by_cases hd : δ=1
    · simp [hd,hW z]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hδ' hd)) (hf z))
        (mul_nonneg hδ (hW z).le)
  have huniq := w1_doubled_uniqueDiff ha ell η hη
  have hScore (k : Fin ell) (z : Phase) :
      fisherScore q a η z k=w z*fisherScore g a η z k :=
    infoGram_fixed_mixture_score g W δ a η z huniq (hf z) (hq z) _
      (hDiff z).hasFDerivWithinAt k
  have hInt : Integrable (fun z=>fisherScore g a η z i*fisherScore g a η z j*(w z)^2*q η z) := by
    refine (hqi η hη i j).congr (ae_of_all _ fun z=>?_ )
    change fisherScore q a η z i*fisherScore q a η z j*q η z=_
    rw [hScore,hScore]
    ring
  have H := infoGram_mixture_entry (g η) W (fun z=>fisherScore g a η z i)
    (fun z=>fisherScore g a η z j) δ (B^2) hδ hδ' (sq_nonneg _) hfi hWi hf1 hW1
    (ae_of_all _ fun z=>⟨(hf z).le,(hW z).le,hq z⟩)
    (ae_of_all _ fun z=>by rw [abs_mul,sq]; exact mul_le_mul (hscore i z) (hscore j z) (abs_nonneg _) hB)
    (hgi η hη i j) hInt
  unfold fisherMatrix
  have he : (∫ z,fisherScore q a η z i*fisherScore q a η z j*q η z)=
    ∫ z,fisherScore g a η z i*fisherScore g a η z j*w z^2*q η z := by
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by dsimp only; rw [hScore,hScore]; ring
  change |(∫ z,fisherScore g a η z i*fisherScore g a η z j*g η z)-∫ z,fisherScore q a η z i*fisherScore q a η z j*q η z|≤_
  rw [he]
  exact H

end RieszChaos.ProofsB
