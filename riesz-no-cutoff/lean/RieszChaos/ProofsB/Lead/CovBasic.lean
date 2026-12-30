module

public import RieszChaos.ProofsB.Lead.FamDefs

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Symmetry of the Hilbert--Schmidt inner product along a fixed basis. -/
lemma cov_hsInner_comm {ι : Type*} (b : HilbertBasis ι ℝ E)
    {U V : E →L[ℝ] E} (hU : IsHilbertSchmidt U) (hV : IsHilbertSchmidt V) :
    hsInner b U V = hsInner b V U := by
  unfold hsInner
  congr 1
  funext i
  exact real_inner_comm _ _

/-- Polarisation identity for the Hilbert--Schmidt norm: `‖E - J‖² = ‖E‖² - 2⟨E,J⟩ + ‖J‖²`
(with `A = E - J`, i.e. `E = A + J`). -/
lemma cov_hsNorm_sub_sq {ι : Type*} (b : HilbertBasis ι ℝ E)
    {A J : E →L[ℝ] E} (hA : IsHilbertSchmidt A) (hJ : IsHilbertSchmidt J)
    (hE : IsHilbertSchmidt (A + J)) :
    hsNorm A hA ^ 2 = hsNorm (A + J) hE ^ 2 - 2 * hsInner b (A + J) J + hsNorm J hJ ^ 2 := by
  have hEA : IsHilbertSchmidt (A + J) := hE
  -- <A,A> = <E,A> - <J,A>
  have h1 : hsInner b (A + J) A = hsInner b A A + hsInner b J A :=
    hsInner_add_left b hA hJ hA
  -- <E,A> = <E,E> - <E,J>
  have h2 : hsInner b (A + J) (A + J) = hsInner b (A + J) A + hsInner b (A + J) J := by
    have := hsInner_add_right b hE hA hJ
    exact this
  -- <J,A> = <J,E> - <J,J>, and <J,E> = <E,J>
  have h3 : hsInner b (A + J) J = hsInner b J (A + J) := cov_hsInner_comm b hE hJ
  have h4 : hsInner b J (A + J) = hsInner b J A + hsInner b J J :=
    hsInner_add_right b hJ hA hJ
  have hAA : hsInner b A A = hsNorm A hA ^ 2 := hsInner_self_eq b hA
  have hEE : hsInner b (A + J) (A + J) = hsNorm (A + J) hE ^ 2 := hsInner_self_eq b hE
  have hJJ : hsInner b J J = hsNorm J hJ ^ 2 := hsInner_self_eq b hJ
  have hJA : hsInner b J A = hsInner b A J := cov_hsInner_comm b hJ hA
  have hAJ : hsInner b A (A + J) = hsInner b A A + hsInner b A J :=
    hsInner_add_right b hA hA hJ
  nlinarith [h1, h2, h3, h4, hAA, hEE, hJJ, hJA]

/-- Part (4) algebra: if `A + J` and `J` are Hilbert--Schmidt then so is `A`. -/
lemma cov_isHilbertSchmidt_of_add {A J : E →L[ℝ] E}
    (hE : IsHilbertSchmidt (A + J)) (hJ : IsHilbertSchmidt J) : IsHilbertSchmidt A := by
  have h := RieszChaos.Proofs.hl_isHilbertSchmidt_sub hE hJ
  rwa [add_sub_cancel_right] at h

/-- Part (4) for the family: `A_t` is Hilbert--Schmidt whenever `A_t + J_t` and `J_t` are. -/
lemma cov_famA_isHilbertSchmidt {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T U : ℝ → H →L[ℝ] H) (t : ℝ)
    (hE : IsHilbertSchmidt (famA U t + famJ T t)) (hJ : IsHilbertSchmidt (famJ T t)) :
    IsHilbertSchmidt (famA U t) :=
  cov_isHilbertSchmidt_of_add hE hJ

end RieszChaos.ProofsB
